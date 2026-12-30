import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.SchurLemma
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGaloisProofs.FunctionalFamilySums
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem nrm_zero {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by simp [LocalCorrespondence.LF.nrm]

theorem tr_sum {x : LocalCorrespondence.LF} {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {U : ∀ i, WD x (d i)} {s : ι → ℂ} {V : WD x n}
    (h : WD.IsSum U s V) (hs : ∀ i, s i = 0) : V.tr = ∑ i, (U i).tr := by
  obtain ⟨hn, j, hj, hr⟩ := h
  refine WeilDeligneDecomposition.tr_dec (j := j) ⟨hn, hj, fun i w => ?_⟩
  rw [(hr i).2 w, hs i, nrm_zero, one_smul]

theorem trace_tensor_eq_mul₂ {x : LocalCorrespondence.LF} {n m l : ℕ} {V : WD x n} {V' : WD x m} {U : WD x l} (h : V.IsTensorProductWD V' U) :
    U.tr = V.tr * V'.tr := by
  obtain ⟨hl, t, hspan, ht⟩ := h
  let L := TensorProduct.lift t
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro c ⟨a, b, rfl⟩
    exact ⟨a ⊗ₜ b, TensorProduct.lift.tmul a b⟩
  have hd : Module.finrank ℂ ((Fin n → ℂ) ⊗[ℂ] (Fin m → ℂ)) = Module.finrank ℂ (Fin l → ℂ) := by
    simp [hl]
  let E := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hsurj, hsurj⟩
  funext w
  have e : (U.ρ w).mulVecLin = E.conj (TensorProduct.map (V.ρ w).mulVecLin (V'.ρ w).mulVecLin) := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨z, rfl⟩ := E.surjective c
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
        show U.ρ w *ᵥ L (a ⊗ₜ b) = L ((TensorProduct.map _ _) (a ⊗ₜ b))
        simpa [L] using (ht a b).2 w
    | add a b ha hb => simp only [map_add, ha, hb]
  show (U.ρ w).trace = (V.ρ w).trace * (V'.ρ w).trace
  calc (U.ρ w).trace = LinearMap.trace ℂ _ (U.ρ w).mulVecLin := (Matrix.trace_toLin'_eq _).symm
  _ = LinearMap.trace ℂ _ (TensorProduct.map (V.ρ w).mulVecLin (V'.ρ w).mulVecLin) := by
      rw [e, LinearMap.trace_conj']
  _ = _ := by
      rw [LinearMap.trace_tensorProduct']
      exact congrArg₂ (· * ·) (Matrix.trace_toLin'_eq _) (Matrix.trace_toLin'_eq _)

theorem res_cast {x y : LocalCorrespondence.LF} {e : LocalCorrespondence.Ext x y} {a b c : ℕ} (h : a = b) (h' : b = c) {U : WD x a} {V : WD x b}
    {W : WD y c} (i : (h ▸ U : WD x b).Iso V) (r : WD.IsRes e (h' ▸ V : WD x c) W) :
    WD.IsRes e ((h.trans h') ▸ U : WD x c) W := by
  subst h h'
  obtain ⟨Y, hY, hY'⟩ := i
  obtain ⟨X, hX, hX'⟩ := r
  refine ⟨X * Y, ?_, fun w' w hw => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, hX' w' w hw, Matrix.mul_assoc, hY' w, Matrix.mul_assoc]

variable {F : Type} [Field F] [NumberField F]

theorem res_congr {K : Type} [Field K] [NumberField K] [Algebra F K] {φ ψ : Fam F} {φ' : Fam K} (h : IsLocallyIsomorphicFamily ψ φ)
    (hr : Res φ φ') : Res ψ φ' := by
  obtain ⟨⟨hre, hco⟩, e, he⟩ := h
  obtain ⟨e', h1, h2, h3, h4⟩ := hr
  refine ⟨e.trans e', fun w i hi => res_cast e e' (he _) (h1 w i hi), ?_, ?_, ?_⟩
  · intro w hw hv; rw [hre]; exact h2 w hw hv
  · intro w hw hv; rw [hre]; exact h3 w hw hv
  · intro w hw hv; rw [hco]; exact h4 w hw hv

def IsSumUpToMonodromy {ι : Type} [Fintype ι] (φ : Fam F) (θ : ι → Fam F) : Prop := (∀ v, (φ.fin v).tr = ∑ i, ((θ i).fin v).tr) ∧
  (∀ w hw, φ.re w hw = ∑ i, (θ i).re w hw) ∧ ∀ w hw, φ.co w hw = ∑ i, (θ i).co w hw

theorem isSumUpToMonodromy_self (φ : Fam F) : IsSumUpToMonodromy φ fun _ : Unit => φ := ⟨fun v => by simp, fun w hw => by simp, fun w hw => by simp⟩

theorem map_shift {α β : Type} [AddZeroClass β] (x : β) (hx : x = 0) (P : Multiset (α × β)) :
    (P.map fun c => (c.1, c.2 + x)) = P := by simp [hx]

theorem exists_isSumUpToMonodromy_of_ofSum {r : LocalCorrespondence.Rec} {S : RamanujanSelberg.RealIsobaricSum F} {φ : Fam F} (hS : IsSum S) (h : OfSum r S φ) :
    ∃ θ : Fin S.r → Fam F, (∀ i, OfForm r (S.f i) (θ i)) ∧ IsSumUpToMonodromy φ θ := by
  obtain ⟨θ, hθ, hv, hre, hco⟩ := h
  refine ⟨θ, hθ, fun v => tr_sum (hv v) fun i => by simp [hS.1 i], fun w hw => ?_, fun w hw => ?_⟩
  · rw [hre]
    exact Finset.sum_congr rfl fun i _ => map_shift _ (hS.1 i) _
  · rw [hco]
    exact Finset.sum_congr rfl fun i _ => map_shift _ (by simp [hS.1 i]) _

theorem sum_bind {α β ι : Type} (s : Finset ι) (P : ι → Multiset α) (f : α → Multiset β) :
    (∑ i ∈ s, P i).bind f = ∑ i ∈ s, (P i).bind f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.add_bind, ih]

theorem bind_sum {α β ι : Type} (s : Finset ι) (P : Multiset α) (f : ι → α → Multiset β) :
    (P.bind fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, P.bind (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, Multiset.bind_add, ih]

theorem realTensor_sum_sum {ι κ : Type} [Fintype ι] [Fintype κ] (P : ι → RealParameter₄) (Q : κ → RealParameter₄) :
    tensorReal (∑ i, P i) (∑ j, Q j) = ∑ p : ι × κ, tensorReal (P p.1) (Q p.2) := by
  refine ((sum_bind _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)).trans
    (Fintype.sum_prod_type fun p : ι × κ => tensorReal (P p.1) (Q p.2)).symm
  exact (congrArg (Multiset.bind (P i)) (funext fun a => sum_bind _ _ _)).trans (bind_sum _ _ _)

theorem complexTensor_sum_sum {ι κ : Type} [Fintype ι] [Fintype κ] (P : ι → ComplexParameter₅) (Q : κ → ComplexParameter₅) :
    tensorComplex (∑ i, P i) (∑ j, Q j) = ∑ p : ι × κ, tensorComplex (P p.1) (Q p.2) := by
  refine ((sum_bind _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)).trans
    (Fintype.sum_prod_type fun p : ι × κ => tensorComplex (P p.1) (Q p.2)).symm
  exact (congrArg (Multiset.bind (P i)) (funext fun a => map_sum (Multiset.mapAddMonoidHom _) _ _)).trans
    (bind_sum _ _ _)

theorem dc_tensor_of_dc {ι κ : Type} [Fintype ι] [Fintype κ] {φ ψ η : Fam F} {a : ι → Fam F} {b : κ → Fam F}
    {μ : ι × κ → Fam F} (h : IsTensorFamily₃ φ ψ η) (ha : IsSumUpToMonodromy φ a) (hb : IsSumUpToMonodromy ψ b) (hμ : ∀ p, IsTensorFamily₃ (a p.1) (b p.2) (μ p)) :
    IsSumUpToMonodromy η μ := by
  refine ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · simp only [trace_tensor_eq_mul₂ ((hμ _).1 v), trace_tensor_eq_mul₂ (h.1 v), ha.1 v, hb.1 v, Finset.sum_mul_sum, Fintype.sum_prod_type]
  · simp only [(hμ _).2.1 w hw, h.2.1 w hw, ha.2.1 w hw, hb.2.1 w hw, realTensor_sum_sum]
  · simp only [(hμ _).2.2 w hw, h.2.2 w hw, ha.2.2 w hw, hb.2.2 w hw, complexTensor_sum_sum]

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem functional_equation_of_dc (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (ho : Ops) {ι : Type} [Fintype ι] {φ : Fam F} {θ : ι → Fam F} (hp : Poly φ)
    (h : IsSumUpToMonodromy φ θ) (hθ : ∀ i, Poly (θ i) ∧ FamilySelfFunctionalEquation ε (θ i)) : FamilySelfFunctionalEquation ε φ := by
  let e := Fintype.equivFin ι
  refine (ho.2.2.2.2 a ε r hL F F).1 (Fintype.card ι) 0 φ (fun i => θ (e.symm i)) Fin.elim0 ?_ hp
    (fun i => hθ _) (fun j => j.elim0)
  refine ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · simp only [Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Option.elim]
    rw [h.1 v, Equiv.sum_comp e.symm (fun i => ((θ i).fin v).tr)]
  · simp only [Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Option.elim]
    rw [h.2.1 w hw, Equiv.sum_comp e.symm (fun i => (θ i).re w hw)]
  · simp only [Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Option.elim]
    rw [h.2.2 w hw, Equiv.sum_comp e.symm (fun i => (θ i).co w hw)]

theorem sph {f : RamanujanSelberg.Form F} {φ : Fam F} (h : OfForm r f φ) : Sph f.φ := by
  obtain ⟨_, _, _, ⟨_, _, hs⟩, _⟩ := h
  filter_upwards [hs] with v hv
  obtain ⟨b, hb, -⟩ := hv
  exact ⟨b, hb⟩

theorem poly_sum (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) (ho : Ops) {S : RamanujanSelberg.RealIsobaricSum F} {φ : Fam F} (hS : IsSum S)
    (h : OfSum r S φ) : Poly φ :=
  ((ho.2.1 a ε r hL F F).2.2.2.2.1 φ φ).2.2 (hM.small a ε r hL F S φ hS h)

theorem isSum_single {f : RamanujanSelberg.Form F} (h : Sph f.φ) : IsSum (single f) := ⟨fun _ => rfl, fun _ => h⟩

theorem poly_form (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) (ho : Ops) {f : RamanujanSelberg.Form F} {φ : Fam F}
    (h : OfForm r f φ) : Poly φ :=
  poly_sum hL hM ho (isSum_single (sph h)) (((ho.1 a ε r hL F F).2.2.2.2.2 f φ).2 h)

theorem exists_tensor_family₂ (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (ho : Ops) (φ ψ : Fam F) : ∃ η, IsTensorFamily₃ φ ψ η := ((ho.1 a ε r hL F F).1 φ ψ).1

theorem family_tensor_comm (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (ho : Ops) {φ ψ η : Fam F} (h : IsTensorFamily₃ φ ψ η) : IsTensorFamily₃ ψ φ η :=
  (((ho.1 a ε r hL F F).2.2.1 φ ψ η η).1 h).2

theorem poly_tensor_family (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (ho : Ops) {φ ψ η : Fam F} (h : IsTensorFamily₃ φ ψ η) (h1 : Poly φ) (h2 : Poly ψ) :
    Poly η :=
  ((ho.2.1 a ε r hL F F).2.2.1 φ ψ η h).2.1 h1 h2

theorem fun_sum (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) (ho : Ops) {S : RamanujanSelberg.RealIsobaricSum F} {φ : Fam F} (hS : IsSum S)
    (h : OfSum r S φ) : Functional ε r φ := by
  rintro η ⟨χ, c, -, hc, ht⟩
  obtain ⟨θ, hθ, hd⟩ := exists_isSumUpToMonodromy_of_ofSum hS h
  choose μ hμ using fun p : Fin S.r × Unit => exists_tensor_family₂ hL ho (θ p.1) c
  refine functional_equation_of_dc hL ho (poly_tensor_family hL ho ht (poly_sum hL hM ho hS h) (poly_form hL hM ho hc))
    (dc_tensor_of_dc ht hd (isSumUpToMonodromy_self c) hμ) fun p => ⟨?_, (hM.rs a ε r hL F _ _ _ _ _ (hθ p.1) hc (hμ p)).1⟩
  exact poly_tensor_family hL ho (hμ p) (poly_form hL hM ho (hθ _)) (poly_form hL hM ho hc)

theorem functional_tensor_of_ofSum (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) (hT : ArtinGalois.InducedDatumApproximation.Tw) (ho : Ops) {S T : RamanujanSelberg.RealIsobaricSum F} {φ ψ η : Fam F}
    (hS : IsSum S) (hT' : IsSum T) (h : OfSum r S φ) (h' : OfSum r T ψ) (hη : IsTensorFamily₃ φ ψ η) :
    Functional ε r η := by
  rintro ζ ⟨χ, c, hn, hc, ht⟩
  obtain ⟨θ, hθ, hd⟩ := exists_isSumUpToMonodromy_of_ofSum hS h
  obtain ⟨θ', hθ', hd'⟩ := exists_isSumUpToMonodromy_of_ofSum hT' h'
  obtain ⟨ψc, hψc⟩ := exists_tensor_family₂ hL ho ψ c
  have hassoc : IsTensorFamily₃ φ ψc ζ := (ho.2.2.1 F F).2.2.1 φ ψ c η ψc ζ hη hψc ht
  choose κ hκ using fun p : Fin T.r × Unit => exists_tensor_family₂ hL ho (θ' p.1) c
  have hd'' := dc_tensor_of_dc hψc hd' (isSumUpToMonodromy_self c) hκ
  have hf : ∀ p : Fin T.r × Unit, ∃ g : RamanujanSelberg.Form F, OfForm r g (κ p) := fun p => by
    obtain ⟨g, hg, -, hae⟩ := (hT F).1 (T.f p.1) χ (hT'.2 _) (sph hc) hn
    exact ⟨g, (hM.compTw a ε r hL F (T.f p.1) g (θ' p.1) (κ p) (hθ' _) hg).2 χ c hn hc (hκ p) hae⟩
  choose g hg using hf
  choose μ hμ using fun q : Fin S.r × (Fin T.r × Unit) => exists_tensor_family₂ hL ho (θ q.1) (κ q.2)
  have hp : Poly η := poly_tensor_family hL ho hη (poly_sum hL hM ho hS h) (poly_sum hL hM ho hT' h')
  refine functional_equation_of_dc hL ho (poly_tensor_family hL ho ht hp (poly_form hL hM ho hc))
    (dc_tensor_of_dc hassoc hd hd'' hμ) fun q => ⟨?_, (hM.rs a ε r hL F _ _ _ _ _ (hθ q.1) (hg q.2) (hμ q)).1⟩
  exact poly_tensor_family hL ho (hμ q) (poly_form hL hM ho (hθ _)) (poly_form hL hM ho (hg _))

theorem fun_ind (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) (ho : Ops) {K : Type} [Field K] [NumberField K] [Algebra F K]
    {φ' : Fam K} {φ : Fam F} (hf : Functional ε r φ') (hp : Poly φ') (hi : Ind φ' φ) : Functional ε r φ := by
  rintro ζ ⟨χ, c, hn, hc, ht⟩
  obtain ⟨g, -, hx⟩ := hM.norm F K χ hn (sph hc)
  obtain ⟨c₀, c', hc₀, hres, hg⟩ := hx a ε r hL
  have hO := ho.1 a ε r hL F F
  have hiso : IsLocallyIsomorphicFamily c c₀ := ((hM.comp a ε r hL F (single χ) fun _ => sph hc).2 c
    ((hO.2.2.2.2.2 χ c).2 hc)).2.2.2 c₀ ((hO.2.2.2.2.2 χ c₀).2 hc₀)
  have hres' : Res c c' := res_congr hiso hres
  have hg' : OfForm r g c' := ((ho.1 a ε r hL K K).2.2.2.2.2 g c').1 hg
  have hgn : g.n = 1 := by
    obtain ⟨e, -⟩ := hres'
    obtain ⟨e1, -⟩ := hc
    obtain ⟨e2, -⟩ := hg'
    omega
  obtain ⟨η', hη'⟩ := exists_tensor_family₂ hL ho φ' c'
  have hind : Ind η' ζ := (ho.2.2.1 F K).1 c ζ c' φ' η' φ hres' (family_tensor_comm hL ho hη') hi (family_tensor_comm hL ho ht)
  exact (hM.indFE a ε r hL F K η' ζ hind (poly_tensor_family hL ho hη' hp (poly_form hL hM ho hg'))).1.2
    (hf η' ⟨g, c', hgn, hg', hη'⟩)

theorem main (hM : Main) (hT : ArtinGalois.InducedDatumApproximation.Tw) (ho : Ops) : FunSum := by
  intro a ε r hL F K _ _ _ _ _ S T φ ψ η hS hT' h h'
  refine ⟨fun_sum hL hM ho hS h, fun hη => ?_, fun θ hi => ?_⟩
  · have hf := functional_tensor_of_ofSum hL hM hT ho hS hT' h h' hη
    exact ⟨hf, fun θ hi => fun_ind hL hM ho hf
      (poly_tensor_family hL ho hη (poly_sum hL hM ho hS h) (poly_sum hL hM ho hT' h')) hi⟩
  · exact fun_ind hL hM ho (fun_sum hL hM ho hS h) (poly_sum hL hM ho hS h) hi

end ArtinGaloisProofs.FunctionalFamilySums

theorem ArtinGalois.LocalConstantReductions.nFunSum_holds : ArtinGalois.LocalConstantReductions.NFunSum := by
  unfold ArtinGalois.LocalConstantReductions.NFunSum
  exact fun _ hM hB ho => ArtinGaloisProofs.FunctionalFamilySums.main hM hB.tw ho
