import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.TateBasis
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Action

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open CategoryTheory Matrix AbelianCuspForms ProPGrothendieck.FW
open scoped Classical

namespace NearOne

theorem exists_isCompl {E V Γ I : Type} [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {n : I → ℕ} {r : ∀ i, Γ → GL (Fin (n i)) E}
    (hr : ∀ i, Semisimple (r i)) (R : Γ → Module.End E V) (f : ∀ i, (Fin (n i) → E) →ₗ[E] V)
    (hf : ∀ i g v, R g (f i v) = f i ((r i g).val *ᵥ v)) (htop : ⨆ i, (f i).range = ⊤)
    {W : Submodule E V} (hW : ∀ g, W.map (R g) ≤ W) :
    ∃ W' : Submodule E V, (∀ g, W'.map (R g) ≤ W') ∧ IsCompl W W' := by
  have hsup {A B : Submodule E V} (hA : ∀ g, A.map (R g) ≤ A) (hB : ∀ g, B.map (R g) ≤ B) (g) :
      (A ⊔ B).map (R g) ≤ A ⊔ B := (Submodule.map_sup ..).trans_le (sup_le_sup (hA g) (hB g))
  obtain ⟨W', ⟨hW', hd⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun W' : Submodule E V => (∀ g, W'.map (R g) ≤ W') ∧ Disjoint W W') ⟨⊥, by simp⟩
  refine ⟨W', hW', hd, codisjoint_iff_le_sup.2 (htop.ge.trans (iSup_le fun i => ?_))⟩
  obtain ⟨Q, hQ, hc⟩ := hr i ((W ⊔ W').comap (f i)) fun g v hv => hsup hW hW' g ⟨_, hv, hf i g v⟩
  have hstable (g) : (Q.map (f i)).map (R g) ≤ Q.map (f i) := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, hQ g v hv, (hf i g v).symm⟩
  have hdisj : Disjoint (W ⊔ W') (Q.map (f i)) := by
    rw [Submodule.disjoint_def]
    rintro _ h ⟨v, hv, rfl⟩
    rw [Submodule.disjoint_def.1 hc.disjoint v h hv, map_zero]
  have hle := hmax ⟨hsup hW' hstable, hd.disjoint_sup_right_of_disjoint_sup_left hdisj⟩ le_sup_left
  rw [LinearMap.range_le_iff_comap, ← hc.sup_eq_top, left_eq_sup, ← Submodule.map_le_iff_le_comap]
  exact le_sup_right.trans (hle.trans le_sup_right)

variable {k : Type} [Field k] {X Y : Fam k}

theorem fn (X : Fam k) (i : Fin X.r) : Fn k (X.F i) := ⟨⟨X.J i, (X.gen i).1⟩, (X.gen i).2⟩

def block {i : Fin X.r} {j : Fin Y.r} (φ : To k (X.F i) →+ To k (Y.F j)) : X.T →+ Y.T :=
  (AddMonoidHom.single (fun j => To k (Y.F j)) j).comp
    (φ.comp (Pi.evalAddMonoidHom (fun i => To k (X.F i)) i))

theorem block_apply {i : Fin X.r} {j : Fin Y.r} (φ : To k (X.F i) →+ To k (Y.F j)) (x : X.T) :
    block φ x = Pi.single j (φ (x i)) := rfl

theorem correspondenceMatrix_block {i : Fin X.r} {j : Fin Y.r} {φ : To k (X.F i) →+ To k (Y.F j)} (h : Co φ) :
    Fam.Mx (block φ) := by
  have h0 (i j) : Co (0 : To k (X.F i) →+ To k (Y.F j)) :=
    ⟨X.F i, inferInstance, inferInstance, 0, .id k _, Fin.elim0, 0, fn X i, fun _ _ _ _ _ => rfl⟩
  refine ⟨Pi.single i (Pi.single j φ), fun i' j' => ?_, fun x j' => ?_⟩
  · obtain rfl | hi := eq_or_ne i' i
    · obtain rfl | hj := eq_or_ne j' j
      · simpa using h
      · simpa [hj] using h0 i' j'
    · simpa [hi] using h0 i' j'
  · rw [Fintype.sum_eq_single i fun i' hi => by simp [hi], block_apply]
    obtain rfl | hj := eq_or_ne j' j <;> simp [*]

variable {K : Type} [Field K] [Algebra K k] {l : ℕ} [Fact l.Prime] {w w' : ℕ}

structure Summand (θ : AlgebraicClosure K ≃ₐ[K] k) (b : (Fin w → ℚ_[l]) →+ X.T) (i : Fin X.r)
    [Algebra K (X.F i)] [IsScalarTower K k (X.F i)] where
  J : AbelianVariety K
  α : Point J (X.F i)
  a : Pl k (X.F i) → Point J k
  T : Tate l J
  basis : (Fin T.N → ℚ_[l]) →+ To k (X.F i)
  proj : (Fin w → ℚ_[l]) →ₗ[ℚ_[l]] Fin T.N → ℚ_[l]
  incl : (Fin T.N → ℚ_[l]) →ₗ[ℚ_[l]] Fin w → ℚ_[l]
  isJacobian : IsJacobian J α a
  isTateBasis : IsTateBasis α a T θ basis
  basis_proj : ∀ v, basis (proj v) = b v i
  apply_incl : ∀ v, b (incl v) = Pi.single i (basis v)
  lift : ∀ g : k ≃ₐ[K] k, ∃ s : X.F i ≃ₐ[K] X.F i,
    X.Ov i g.toRingEquiv s.toRingEquiv ∧ mapPoint J s.toAlgHom α = α

variable {θ : AlgebraicClosure K ≃ₐ[K] k} {b : (Fin w → ℚ_[l]) →+ X.T}
  {b' : (Fin w' → ℚ_[l]) →+ Y.T}

theorem exists_summand (hJ : JacobianExists) (hF : FaltingsHolds) (hD : Descent)
    (hT : TorsionOfJacobian) [CharZero k] [IsAlgClosure ℚ k] (hb : Fam.Bs b) (i : Fin X.r) :
    ∃ S : Finset k, ∀ (K : Type) [Field K] [NumberField K] [Algebra K k] [IsAlgClosure K k]
      [Algebra K (X.F i)] [IsScalarTower K k (X.F i)] (θ : AlgebraicClosure K ≃ₐ[K] k),
      ↑S ⊆ Set.range (algebraMap K k) → Nonempty (Summand θ b i) := by
  have := IsAlgClosure.isAlgClosed ℚ (K := k)
  obtain ⟨S, hS⟩ := hD k (X.F i) (X.J i) (X.gen i).1 (X.gen i).2
  refine ⟨S, fun K _ _ _ _ _ _ θ hK => ?_⟩
  obtain ⟨F₀, h₀⟩ : ∃ F₀ : IntermediateField K (X.F i), F₀ = .adjoin K (X.J i) := ⟨_, rfl⟩
  obtain ⟨_, hfn, hV, hlift⟩ := hS K F₀ hK h₀
  obtain ⟨J, α, a, hjac, -⟩ := hJ K k F₀ (X.F i) hfn hV
  obtain ⟨T⟩ := (hF K l).tate J
  obtain ⟨c, hc⟩ := exists_isTateBasis hT (fn X i) hjac T θ
  obtain ⟨P, hP⟩ := exists_linear_lift hc.ker hc.range
    ((Pi.evalAddMonoidHom (fun i => To k (X.F i)) i).comp b) fun v hv => by simp [(hb.1 v).2 hv]
  obtain ⟨I, hI⟩ := exists_linear_lift hb.1 hb.2
    ((AddMonoidHom.single (fun i => To k (X.F i)) i).comp c) fun v hv => by simp [(hc.ker v).2 hv]
  refine ⟨J, _, a, T, c, P, I, hjac, hc, hP, hI, fun g => ?_⟩
  obtain ⟨s, hs, hfix⟩ := hlift g
  exact ⟨s, ⟨hs, fun z hz => hfix z (h₀ ▸ IntermediateField.subset_adjoin K _ hz)⟩,
    TateBasis.mapPoint_eq_self (IsScalarTower.toAlgHom K F₀ _) s (fun z => hfix z.1 z.2) α⟩

variable [∀ i, Algebra K (X.F i)] [∀ i, IsScalarTower K k (X.F i)] [∀ j, Algebra K (Y.F j)]
  [∀ j, IsScalarTower K k (Y.F j)] {σ : GaloisGroup K} {u : X.T →+ X.T} {u' : Y.T →+ Y.T}
  {i : Fin X.r} {j : Fin Y.r} {M : Module.End ℚ_[l] (Fin w → ℚ_[l])}

theorem Summand.galoisAction_apply_eq_basis_mulVec (m : Summand θ b i) (hu : X.Ga (θ.autCongr σ).toRingEquiv u) {x : X.T}
    {v : Fin m.T.N → ℚ_[l]} (hx : m.basis v = x i) : u x i = m.basis ((m.T.ρ σ).val *ᵥ v) := by
  obtain ⟨s, hs, hα⟩ := m.lift (θ.autCongr σ)
  rw [← m.isTateBasis.gal σ s hs.1 hα, hx]
  exact ph_symm_of_galoisAction hu hs x

theorem galoisAction_single (m : ∀ i, Summand θ b i) (hu : X.Ga (θ.autCongr σ).toRingEquiv u)
    (x : To k (X.F i)) : u (Pi.single i x) = Pi.single i (u (Pi.single i x) i) := by
  funext j
  obtain rfl | hj := eq_or_ne j i
  · simp
  · rw [(m j).galoisAction_apply_eq_basis_mulVec hu (v := 0) (by simp [hj])]
    simp [hj]

theorem Summand.proj_comp (m : Summand θ b i) (hu : X.Ga (θ.autCongr σ).toRingEquiv u)
    (hM : Fam.On b b u M) : m.proj ∘ₗ M = toLin' (m.T.ρ σ).val ∘ₗ m.proj :=
  linear_lift_unique m.isTateBasis.ker fun v => by
    rw [LinearMap.comp_apply, m.basis_proj, hM]
    exact m.galoisAction_apply_eq_basis_mulVec hu (m.basis_proj v)

theorem comp_incl (hb : Fam.Bs b) (m : ∀ i, Summand θ b i)
    (hu : X.Ga (θ.autCongr σ).toRingEquiv u) (hM : Fam.On b b u M) (i : Fin X.r) :
    M ∘ₗ (m i).incl = (m i).incl ∘ₗ toLin' ((m i).T.ρ σ).val :=
  linear_lift_unique hb.1 fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hM, (m i).apply_incl, (m i).apply_incl,
      galoisAction_single m hu, (m i).galoisAction_apply_eq_basis_mulVec hu (v := v) (by simp), toLin'_apply]

theorem sum_incl_proj (hb : Fam.Bs b) (m : ∀ i, Summand θ b i) (v : Fin w → ℚ_[l]) :
    ∑ i, (m i).incl ((m i).proj v) = v := by
  have h : ∑ i, (m i).incl ∘ₗ (m i).proj = .id := linear_lift_unique hb.1 fun v => by
    simp [Summand.apply_incl, Summand.basis_proj, Finset.univ_sum_single]
  simpa using LinearMap.congr_fun h v

theorem exists_action (hb : Fam.Bs b) (m : ∀ i, Summand θ b i)
    (hA : ↑X.A ⊆ Set.range (algebraMap K k)) (σ : GaloisGroup K) :
    ∃ u M, X.Ga (θ.autCongr σ).toRingEquiv u ∧ Fam.On b b u M := by
  obtain ⟨u, hu⟩ := exists_galoisAction_torsion (X := X) (g := (θ.autCongr σ).toRingEquiv)
    (fun c hc => by obtain ⟨c, rfl⟩ := hA hc; exact (θ.autCongr σ).commutes c)
    fun i => let ⟨_, hs, _⟩ := (m i).lift (θ.autCongr σ); ⟨_, hs⟩
  exact ⟨u, (exists_on hb hb u).imp fun _ h => ⟨hu, h⟩⟩

theorem block_comp (hT : TorsionOfJacobian) [IsAlgClosed k] (m : Summand θ b i)
    (m' : ∀ j, Summand θ b' j) {f : m.J.X ⟶ (m' j).J.X} {φ : To k (X.F i) →+ To k (Y.F j)}
    (hφ : ∀ x y, SumsTo m.J m.a x y → SumsTo (m' j).J (m' j).a (φ x) (y ≫ f))
    (hu : X.Ga (θ.autCongr σ).toRingEquiv u) (hu' : Y.Ga (θ.autCongr σ).toRingEquiv u') :
    (block φ).comp u = u'.comp (block φ) := by
  obtain ⟨e, -, hsum, -, hgal⟩ := hT K k _ _ _ _ (fn X i) m.isJacobian
  obtain ⟨e', hinj, hsum', -, hgal'⟩ := hT K k _ _ _ _ (fn Y j) (m' j).isJacobian
  obtain ⟨s, hs, hα⟩ := m.lift (θ.autCongr σ)
  obtain ⟨s', hs', hα'⟩ := (m' j).lift (θ.autCongr σ)
  have he (x) : (e' (φ x)).toMul = (e x).toMul ≫ f := (hsum' _ _).1 (hφ _ _ ((hsum _ _).2 rfl))
  refine AddMonoidHom.ext fun x => ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, block_apply, block_apply, galoisAction_single m' hu']
  refine congrArg _ (hinj (Additive.toMul.injective ?_))
  rw [he, (hgal (θ.autCongr σ) s hs.1 hα _ _).1 (ph_symm_of_galoisAction hu hs x),
    (hgal' (θ.autCongr σ) s' hs'.1 hα' _ _).1 (ph_symm_of_galoisAction hu' hs' _), Pi.single_eq_same, he]
  exact Category.assoc _ _ _

theorem mem_span [NumberField K] [CharZero k] [IsAlgClosed k] (hF : Faltings K l)
    (hT : TorsionOfJacobian) (hH : HomIsCorrespondence) (hb : Fam.Bs b) (hb' : Fam.Bs b')
    (m : ∀ i, Summand θ b i) (m' : ∀ j, Summand θ b' j)
    {N : (Fin w → ℚ_[l]) →ₗ[ℚ_[l]] Fin w' → ℚ_[l]}
    (hN : ∀ σ, ∃ u u' M M', X.Ga (θ.autCongr σ).toRingEquiv u ∧
      Y.Ga (θ.autCongr σ).toRingEquiv u' ∧ Fam.On b b u M ∧ Fam.On b' b' u' M' ∧ N ∘ₗ M = M' ∘ₗ N) :
    N ∈ Submodule.span ℚ_[l] {M | ∃ φ, Fam.Mx φ ∧ (∀ σ u u', X.Ga (θ.autCongr σ).toRingEquiv u →
      Y.Ga (θ.autCongr σ).toRingEquiv u' → φ.comp u = u'.comp φ) ∧ Fam.On b b' φ M} := by
  have hsum : N = ∑ i, ∑ j, (m' j).incl ∘ₗ
      toLin' ((m' j).proj ∘ₗ N ∘ₗ (m i).incl).toMatrix' ∘ₗ (m i).proj := by
    refine LinearMap.ext fun v => ?_
    simp only [toLin'_toMatrix', LinearMap.sum_apply, LinearMap.comp_apply, sum_incl_proj hb']
    rw [← map_sum, sum_incl_proj hb]
  rw [hsum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have hB := hF.hom _ _ (m i).T (m' j).T ((m' j).proj ∘ₗ N ∘ₗ (m i).incl).toMatrix' fun σ => by
    obtain ⟨u, u', M, M', hu, hu', hM, hM', h⟩ := hN σ
    apply toLin'.injective
    rw [toLin'_mul, toLin'_mul, toLin'_toMatrix', LinearMap.comp_assoc, LinearMap.comp_assoc,
      ← comp_incl hb m hu hM, ← LinearMap.comp_assoc _ M, h]
    simp only [← LinearMap.comp_assoc, (m' j).proj_comp hu' hM']
  generalize ((m' j).proj ∘ₗ N ∘ₗ (m i).incl).toMatrix' = B at hB
  induction hB using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨f, _, hf⟩ := hB
    obtain ⟨φ, hco, hφ⟩ :=
      hH K k _ _ _ _ _ _ _ _ f (fn X i) (fn Y j) (m i).isJacobian (m' j).isJacobian
    refine Submodule.subset_span
      ⟨block φ, correspondenceMatrix_block hco, fun _ _ _ => block_comp hT (m i) m' hφ, fun v => ?_⟩
    rw [block_apply, ← (m i).basis_proj, (m i).isTateBasis.hom (m' j).isTateBasis hφ hf]
    exact (m' j).apply_incl _
  | zero => simp
  | add _ _ _ _ h h' =>
    rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
    exact add_mem h h'
  | smul c _ _ h =>
    rw [_root_.map_smul, LinearMap.smul_comp, LinearMap.comp_smul]
    exact Submodule.smul_mem _ c h

theorem exists_numberField [CharZero k] [IsAlgClosure ℚ k] (S : Finset k) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra K k), IsAlgClosure K k ∧
      ↑S ⊆ Set.range (algebraMap K k) ∧
      ∀ g : RingAut k, (∀ c ∈ S, g c = c) → ∃ g' : k ≃ₐ[K] k, g'.toRingEquiv = g := by
  let K := IntermediateField.adjoin ℚ (S : Set k)
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨K, inferInstance, ⟨⟩, inferInstance, ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩,
    fun c hc => ⟨⟨c, IntermediateField.subset_adjoin ℚ _ hc⟩, rfl⟩,
    fun g hg => ⟨.ofRingEquiv (f := g) fun c => ?_, rfl⟩⟩
  refine RingHom.eqOn_field_closure (f := g.toRingHom) (g := .id k) ?_ c.2
  rintro x (⟨q, rfl⟩ | hx)
  · simp
  · exact hg x hx

end NearOne

open NearOne in
theorem faltingsNearOne_of : JacobianExists → FaltingsHolds → Descent → TorsionOfJacobian →
    HomIsCorrespondence → FaltingsNearOne := by
  intro hJ hF hD hT hH k _ _ _ X Y l _ w w' b b' hb hb'
  have := IsAlgClosure.isAlgClosed ℚ (K := k)
  choose A hA using exists_summand hJ hF hD hT hb
  choose A' hA' using exists_summand hJ hF hD hT hb'
  refine ⟨X.A ∪ Y.A ∪ Finset.univ.biUnion A ∪ Finset.univ.biUnion A', fun S hS => ?_⟩
  intro U G
  obtain ⟨K, _, _, _, _, hK, hfix⟩ := exists_numberField S
  replace hS := (Finset.coe_subset.2 hS).trans hK
  simp only [Finset.coe_union, Finset.coe_biUnion, Set.union_subset_iff, Set.iUnion_subset_iff,
    Finset.coe_univ, Set.mem_univ, forall_const] at hS
  obtain ⟨⟨⟨hX, hY⟩, hAK⟩, hAK'⟩ := hS
  let _ (Z : Fam k) (i) : Algebra K (Z.F i) := ((algebraMap k _).comp (algebraMap K k)).toAlgebra
  have _ (Z : Fam k) (i) : IsScalarTower K k (Z.F i) := .of_algebraMap_eq' rfl
  have θ := IsAlgClosure.equiv K (AlgebraicClosure K) k
  have m (i) := (hA i K θ (hAK i)).some
  have m' (j) := (hA' j K θ (hAK' j)).some
  choose u R hu hR using exists_action hb m hX
  choose u' R' hu' hR' using exists_action hb' m' hY
  have hG (σ) : (R σ, R' σ) ∈ G := by
    refine ⟨(u σ, u' σ), ⟨_, fun c hc => ?_, hu σ, hu' σ⟩, hR σ, hR' σ⟩
    obtain ⟨c, rfl⟩ := hK hc
    exact (θ.autCongr σ).commutes c
  have hU : ∀ v ∈ U, ∃ σ, v = (u σ, u' σ) := by
    rintro v ⟨g, hg, h, h'⟩
    obtain ⟨g, rfl⟩ := hfix g hg
    obtain ⟨σ, rfl⟩ := θ.autCongr.surjective g
    exact ⟨σ, Prod.ext (galoisAction_torsion_unique h (hu σ)) (galoisAction_torsion_unique h' (hu' σ))⟩
  refine ⟨fun W hW => ?_, fun N hN => ?_⟩
  · have htop : ⨆ i, (m i).incl.range = ⊤ := Submodule.eq_top_iff'.2 fun v =>
      sum_incl_proj hb m v ▸ Submodule.sum_mem_iSup fun i => LinearMap.mem_range_self _ _
    obtain ⟨W', hW', hc⟩ := NearOne.exists_isCompl (fun i => (hF K l).semisimple _ (m i).T) R
      (fun i => (m i).incl) (fun i σ => LinearMap.congr_fun (comp_incl hb m (hu σ) (hR σ) i)) htop
      fun σ => hW _ (hG σ)
    refine ⟨W', fun M ⟨v, hv, hM, _⟩ => ?_, hc⟩
    obtain ⟨σ, rfl⟩ := hU v hv
    exact on_unique hb (hR σ) hM ▸ hW' σ
  · refine Submodule.span_mono ?_ (mem_span (hF K l) hT hH hb hb' m m' fun σ =>
      ⟨_, _, _, _, hu σ, hu' σ, hR σ, hR' σ, hN _ (hG σ)⟩)
    refine fun M ⟨φ, hφ, hcomm, hM⟩ => ⟨φ, hφ, fun v hv => ?_, hM⟩
    obtain ⟨σ, rfl⟩ := hU v hv
    exact hcomm σ _ _ (hu σ) (hu' σ)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
