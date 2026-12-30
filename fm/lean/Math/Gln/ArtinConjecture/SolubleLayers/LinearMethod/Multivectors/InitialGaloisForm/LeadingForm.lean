import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.LeadingFormCocycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.Chart
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ContinuousCocycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.UniversalCocycles
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm
open Crys Root Lines
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D : Setting p} (Z : R.Zeta D) {T : Fix.Lev D.K}

namespace SeedLeadingForm
theorem map_ρ {ρ₀ : D.GK → Matrix (ZMod p) (ZMod p) C} (X : Form D T ρ₀) (χ : Chars _ C) (g) :
    X.ρ.map (X.point.evHom χ) g = (χ (toTorus _ _ g) : C) • ρ₀ g := Matrix.ext (X.ev_ρ χ g)

theorem mem_cocycles {B : Type} [CommRing B] [IsLocalRing B] [Algebra B C] (pt : IsPoint (algebraMap B C)) {W : MatRep D.GK (ZMod p) C} {J h}
    (a : IsContCocycle B (W.tensor C) J h) : h ∈ Blk.cocycles W := ⟨continuous_pi fun i => Crys.continuous_of_isCont pt (a.cont.apply i), a.mul⟩

theorem ψ₀_comm {S : Site p C A (ZMod p)} {b : S.β} {s} (h : s ∈ commutator (S.H b.1)) : S.ψ₀ b s = 1 := by
  rw [Site.ψ₀, show S.ψ b s = 1 from Abelianization.commutator_subset_ker (S.ψ b).toMonoidHom h]; simp

theorem ρ_dec {S : Site p C A (ZMod p)} (G : Geo S) (u s) : G.ρ.map G.ι₀ (G.dec u s) = .diagonal fun i => S.ψ₀ (u, i) s := Matrix.ext (G.ρ_dec u s)

theorem sel {S : Site p C A (ZMod p)} (G : Geo S) {Q : n → Marked p} {χ} (clean : χ ∈ S.clean) {y : S.Pos C} {c : ∀ k : S.Slot, S.H k.1.1 →₀ C}
    (comm : ∀ k, ∀ s ∈ (c k).support, s ∈ commutator (S.H k.1.1))
    (cut : ∀ b, ∀ z ∈ S.Z₀ b χ, (∀ j, Finsupp.linearCombination C z (c ⟨b, j⟩) = 0) → z ∈ Submodule.span C (.range fun j => y ⟨b, j⟩))
    {h} (coc : h ∈ Blk.cocycles (G.tw G.ι₀ χ)) (unr : ∀ g ∈ inertiaOff G.K.toSubgroup (G.T ∪ primes G.K Q), h g = 0)
    (z : ∀ k, ((c k).sum fun s a => a * h (G.dec _ s) k.1.2) = 0) : G.IsSelmerCocycle G.ι₀ χ Q (S.vec y) h := by
  obtain ⟨μ, hμ⟩ : ∃ μ : S.V C, ∀ b s, χ (S.π b.1 s) * S.ψ₀ b s = μ b s := ⟨_, fun _ _ => rfl⟩
  have act (u s t j) : (G.tw G.ι₀ χ (G.dec u s) *ᵥ t) j = μ (u, j) s * t j := by
    rw [Geo.tw, ρ_dec, ← Matrix.diagonal_smul, Matrix.mulVec_diagonal, G.tor_dec, ← hμ]; rfl
  have ne (b) : μ b (S.base b.1) - 1 ≠ 0 := fun e => S.base_ne χ clean b (by rw [← Site.ψ₀, hμ, sub_eq_zero.1 e]; exact .one)
  choose t ht using fun b : S.β => (ne b).isUnit.dvd (a := h (G.dec b.1 (S.base b.1)) b.2)
  let w : S.V C := fun b s => h (G.dec b.1 s) b.2 - (μ b s - 1) * t b
  refine ⟨coc, unr, w, ?_, fun u => ⟨fun j => t (u, j), fun s j => by simp only [w, Pi.sub_apply, act]; ring⟩⟩
  rw [← Finset.univ_sum_single w]
  refine Submodule.sum_mem _ fun b _ => (Submodule.span_le (p := (Submodule.span C (.range (S.vec y))).comap (.single C (fun b : S.β => S.H b.1 → C) b))).2
    (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨⟨b, j⟩, rfl⟩) (cut b (w b) ⟨?_, sub_eq_zero.2 (ht b), fun s s' => ?_⟩ fun j => ?_)
  · have : Continuous (μ b) := ((Units.continuous_val.comp (χ.continuous.comp (S.π _).continuous)).mul
      ((IsJet.r (C := C) (A := A)).toLinearMap.continuous_of_finiteDimensional.comp (Units.continuous_val.comp (S.ψ b).continuous))).congr (hμ b)
    exact ((continuous_apply _).comp (coc.1.comp (G.dec _).continuous)).sub ((this.sub continuous_const).mul continuous_const)
  · simp only [w, map_mul, coc.2, Pi.add_apply, act, ← hμ, Site.ψ₀, Units.val_mul]; ring
  · refine (Finsupp.sum_congr fun s m => ?_).trans (z ⟨b, j⟩)
    have e : S.π b.1 s = 1 := Abelianization.commutator_subset_ker (S.π b.1).toMonoidHom (comm ⟨b, j⟩ s m)
    simp [w, ← hμ, e, ψ₀_comm (b := b) (comm ⟨b, j⟩ s m)]

theorem no_inv {L : R.Level D} {Q : n → Marked p} (cov : L.Covers Q T) {χ} (clean : χ ∈ L.clean) (eul : IsUnit (ev R.ι (Z.eul L Q T) χ)) (w)
    (m : w ∈ (T.S \ primes D.K Q) \ pPlaces p) : ∃ a g : D.GK, g • a • w = a • w ∧ IsUnit (L.geo.tw L.geo.ι₀ χ g - 1) := by
  by_cases h : w ∈ L.T
  · obtain ⟨g, d, -, u⟩ := L.clean_tame χ clean w ⟨h, m.2⟩
    have := (u 1 one_pos).map (IsJet.r (C := C) (A := A)).mapMatrix
    rw [pow_one, map_sub, map_one, map_smul] at this
    exact ⟨1, g, by rw [one_smul]; exact Place.mem_D.1 d, this⟩
  have ps := T.level.toIsPrimeSet.diff (L.level.union (isPrimeSet_primes D.K Q)).stable
  obtain ⟨v, a, e⟩ : ∃ (v : MulAction.orbitRel.Quotient D.K.toSubgroup (Place p)) (a : D.GK), a • w = v.out :=
    ⟨⟦w⟧, Quotient.mk_out (s := MulAction.orbitRel D.K.toSubgroup _) w⟩
  have mv : v.out ∈ T.S \ (L.T ∪ primes D.K Q) := e ▸ ps.stable a a.2 w ⟨m.1.1, not_or_intro h m.1.2⟩
  have out : v.out ∉ D.pR := fun k => mv.2 (.inl (KuriharaTheta.pR_subset_level L k))
  let f := (IsJet.r (C := C) (A := A)).toRingHom.comp (R.point.evHom χ)
  have u : IsUnit (f (Z.eul L Q T)) := eul.map (IsJet.r (C := C))
  have pr (F : _ → Iwasawa R.Λ L.G) := finprod_mem_eq_finite_toFinset_prod F (System.finite_out ps)
  simp only [Set.mem_setOf_eq] at pr
  rw [Zeta.eul, map_mul, IsUnit.mul_iff, pr, map_prod f, IsUnit.prod_iff] at u
  replace u := u.2 v ((Set.Finite.mem_toFinset _).2 mv)
  have fr : v.out.IsFrob D.K (inK D.K.toSubgroup (Classical.epsilon (v.out.IsFrob D.K))) := by
    have := Classical.epsilon_spec (v.out.exists_isFrob D.K); rwa [inK_of_mem this.1]
  generalize inK D.K.toSubgroup (Classical.epsilon (v.out.IsFrob D.K)) = g at u fr
  refine ⟨a, g, e ▸ Place.mem_D.1 fr.mem_D, IsUnit.sub_iff.1 ((Matrix.isUnit_iff_isUnit_det _).2 ?_)⟩
  rw [← Z.frob _ (out ∘ .inr) (cov.good.good _ mv.1 (out ∘ .inl)) (cov.good.deep _ mv.1 (out ∘ .inl)) g fr, ← Det.map_poly, Z.ρ_eq L.le,
    Polynomial.aeval_def, Polynomial.hom_eval₂, show f.comp (algebraMap R.Λ _) = L.geo.ι₀ from
      RingHom.ext fun a => congrArg (IsJet.r (C := C)) (ev_algebraMap (p := p) R.ι a χ),
    show f (Iwasawa.of R.Λ (L.tor g)) = χ (L.tor g) from (congrArg (IsJet.r (C := C)) (ev_of (p := p) R.ι _ χ)).trans (AlgHom.commutes _ _),
    ← Polynomial.eval_map, ← Det.map_poly, Det.map_of, Det.of_poly, Amitsur.eval_charpolyRev] at u
  exact u

theorem along {ρ₀ : D.GK → Matrix (ZMod p) (ZMod p) C} (X : Form D T ρ₀) (χ : Chars (Torus D.K.toSubgroup T.S) C)
    [Algebra (Iwasawa X.Λ (Torus D.K.toSubgroup T.S)) C] (eo : X.point.evHom χ = algebraMap _ C) {S} {Q : n → Marked p} {ℓ : n → ZMod p → C}
    (hS : Rep.Tame D.K S) (hQ : IsNew D.K S Q) (eT : S ∪ primes D.K Q = T.S) (σ : Fin (Rep.half D.K (ZMod p)) ≃ Idx D)
    (hτ : ∀ i, χ (toTorus _ _ (inK _ (Q i).τ)) = 1 ∧ ρ₀ (inK _ (Q i).τ) = 1)
    (hφ : ∀ i, χ (toTorus _ _ (inK _ (Q i).φ)) = 1 ∧ IsLineMat 1 (ρ₀ (inK _ (Q i).φ)) (ℓ i) 0 0) (c : ∀ k : Idx D, k.1.1.K.fixingSubgroup →₀ C)
    (comm : ∀ k, ∀ s ∈ (c k).support, s ∈ commutator k.1.1.K.fixingSubgroup ∧ ρ₀ (D.B.loc D.K k.1.1.emb s) = 1) :
    ∃ (M : Rep.GModel (K := D.K) (Iwasawa X.Λ (Torus D.K.toSubgroup T.S)) (X.ρ.map (X.point.evHom χ)) T.S (S \ pPlaces p) (Fin (Rep.half D.K (ZMod p)) ⊕ n))
      (c' : Idx D → Rep.Chain D.K C (ZMod p)),
      (∀ k (h : D.GK → ZMod p → C), ((c' k).sum fun g a => a ⬝ᵥ h g) = (c k).sum fun s a => a * h (D.B.loc D.K k.1.1.emb s) k.1.2) ∧
      ∀ l, Lead (fun ξ : Disc p C => X.val (χ * ξ.comp l) c) (Fintype.card n) (∑ J, algebraMap ℚ_[p] C (dirMono Q l J) * M.num Q ℓ (c' ∘ σ) J) := by
  have : CA.IsCNL (Iwasawa X.Λ (Torus D.K.toSubgroup T.S)) := {}
  let c' (k : Idx D) : Rep.Chain D.K C (ZMod p) := ((c k).mapRange (fun a => (Pi.single k.1.2 a : ZMod p → C)) (by simp)).embDomain
    ⟨D.B.loc D.K k.1.1.emb, fun _ _ e => Subtype.ext (D.B.dec_injective k.1.1.emb (congrArg Subtype.val e))⟩
  have sum (k) (h : D.GK → ZMod p → C) : ((c' k).sum fun g a => a ⬝ᵥ h g) = (c k).sum fun s a => a * h (D.B.loc D.K k.1.1.emb s) k.1.2 := by
    exact Finsupp.sum_embDomain.trans ((Finsupp.sum_mapRange_index (h := fun s a => a ⬝ᵥ h (D.B.loc D.K k.1.1.emb s)) fun _ => zero_dotProduct _).trans
      (Finsupp.sum_congr fun _ _ => single_dotProduct ..))
  have of (χ : Chars (Torus D.K.toSubgroup T.S) C) (g) : X.point.evHom χ (.of X.Λ g) = χ g := ev_of (p := p) X.ι g χ
  obtain ⟨M, F, lim, eq⟩ := expand (K := D.K) (ℓ := ℓ) hS hQ eT X.rep X.M σ (𝓕 := ⨆ l, (Disc.centre p C).map fun ξ => χ * ξ.comp l)
    (fun χ : Chars (Torus D.K.toSubgroup T.S) C => X.point.evHom χ) eo (fun a => Filter.tendsto_iSup.2 fun l => Filter.tendsto_map' <| by
      have := Crys.Lead.of_approx (((X.point.hol_ev (p := p) a).affine χ l) _ Disc.affinoid)
      rw [show χ * (1 : Disc p C).comp l = χ from mul_one χ] at this
      exact Filter.Tendsto.congr (fun _ => by simp) this)
    (fun i => .of X.Λ (toTorus _ _ (inK _ (Q i).τ)) - 1) (fun i => 1 - .of X.Λ (toTorus _ _ (inK _ (Q i).φ)))
    (fun i => by simp only [map_sub, map_one, of, (hτ i).1, (hφ i).1, Units.val_one, sub_self, and_self])
    (fun i x => by rw [map_ρ, add_sub_cancel, of, (hτ i).2, Matrix.vecMul_smul, Matrix.vecMul_one])
    (fun i x => by rw [map_ρ, sub_sub_cancel, of, Matrix.vecMul_smul, (hφ i).2.2, sub_zero, one_smul])
    (fun i => by rw [map_ρ, (hφ i).1, Units.val_one, one_smul]; exact (hφ i).2) c' fun k => ⟨_, D.B.place_mem k.1.1.emb, fun g hg => by
      obtain ⟨s, m, rfl⟩ : ∃ s ∈ (c k).support, D.B.loc D.K k.1.1.emb s = g := (Finset.mem_map.1 hg).imp fun _ => .imp_left (Finsupp.support_mapRange ·)
      have e : toTorus _ T.S (D.B.loc D.K k.1.1.emb s) = 1 :=
        Abelianization.commutator_subset_ker ((toTorus _ T.S).comp (D.B.loc D.K k.1.1.emb)).toMonoidHom (comm k s m).1
      exact ⟨D.B.mem_D.2 ⟨s, rfl⟩, fun x => by rw [map_ρ, e, map_one, (comm k s m).2]; exact one_smul _ _⟩⟩
  clear_value c'
  refine ⟨M, c', sum, fun l => ?_⟩
  have mono (J : Finset n) := ((Crys.Lead.prod J fun i _ => Crys.Lead.apply (C := C) (l (toTorus _ _ (inK _ (Q i).τ)))).mul
    (Crys.Lead.prod Jᶜ fun i _ => (Crys.Lead.apply (C := C) (l (toTorus _ _ (inK _ (Q i).φ)))).map (-.id C C))).mul
    (F' := fun ξ => F (χ * ξ.comp l) J) (m := 0) ((Filter.tendsto_map'_iff.1 (Filter.tendsto_iSup.1 (lim J) l)).congr fun _ => by simp)
  simp only [zero_add, Finset.card_compl_add_card] at mono
  have d (J) : algebraMap ℚ_[p] C (dirMono Q l J) = _ := Expansion.map_mono ((algebraMap ℚ_[p] C).comp PadicInt.Coe.ringHom) _ _ J
  simp only [d, map_neg]
  refine Filter.Tendsto.congr' ((Filter.eventually_map.1 (Filter.eventually_iSup.1 eq l)).mono fun ξ e => congrArg ((ξ.t ^ Fintype.card n)⁻¹ • · : C → C) ?_)
    (Crys.Lead.sum .univ fun J _ => mono J)
  refine .trans (Finset.sum_congr rfl fun J _ => (mul_comm _ _).trans (congrArg _ ?_)) (e.symm.trans ?_)
  · simp only [Expansion.mono, Function.comp_apply, map_sub (X.point.evHom _), map_one, of]; simp [hτ, hφ]
  · refine congrArg (fun N => ((X.B (χ * ξ.comp l)).fromRows N).det) (Matrix.ext fun k j => ?_)
    exact (Finset.sum_apply ..).trans ((sum k fun g i => X.u (χ * ξ.comp l) g i j).trans (by simp [Finsupp.linearCombination_apply, Finsupp.sum, Form.row]))
end SeedLeadingForm

theorem Form.cocycle {ρ₀ : D.GK → Matrix (ZMod p) (ZMod p) C} (X : Form D T ρ₀) {χ x} (h : X.B χ *ᵥ x = 0) :
    (X.u χ · *ᵥ x) ∈ Blk.cocycles fun g => (χ (toTorus _ _ g) : C) • ρ₀ g := by
  let _ := (X.point.evHom χ).toAlgebra
  have b : IsSymbol _ _ _ _ _ := (X.M.presents.base_symbol C C).mapsTo h
  rw [← funext (SeedLeadingForm.map_ρ X χ)]
  exact SeedLeadingForm.mem_cocycles (X.point.isPoint_evHom χ) (b.cocycle (fun g => Rep.PluckerModels.stable_tame T.level g g.2) X.M.mem)

theorem Form.lead {L : R.Level D} {Q : n → Marked p} (lines : L.geo.AreLines Q) (cov : L.Covers Q T) {χ} (clean : χ ∈ L.clean)
    (eul : IsUnit (ev R.ι (Z.eul L Q T) χ)) (X : Form D T (L.geo.ρ.map L.geo.ι₀)) {y : L.site.Pos C} (mem : ∀ k, y k ∈ L.site.Z₀ k.1 χ)
    {c : ∀ k : Idx D, k.1.1.K.fixingSubgroup →₀ C} (comm : ∀ k, ∀ s ∈ (c k).support, s ∈ commutator k.1.1.K.fixingSubgroup)
    (cut : ∀ b, ∀ z ∈ L.site.Z₀ b χ, (∀ j, Finsupp.linearCombination C z (c ⟨b, j⟩) = 0) ↔ z ∈ Submodule.span C (.range fun j => y ⟨b, j⟩)) :
    ∃ d, L.geo.Tied L.geo.ι₀ χ Q (L.site.vec y) d ∧ (∀ J, L.geo.Acyclic χ Q (L.site.vec y) J → d J ≠ 0) ∧ ∀ l, IsTame (T := T) l →
      Lead (fun ξ : Disc p C => X.val (χ.comp (L.proj T) * ξ.comp l) c) (Fintype.card n) (∑ J, algebraMap ℚ_[p] C (dirMono Q l J) * d J) := by
  obtain ⟨χ₁, e₁, pr⟩ : ∃ χ₁, χ.comp (L.proj T) = χ₁ ∧ ∀ g, χ₁ (toTorus _ _ g) = χ (L.tor g) := ⟨_, rfl, fun g => congrArg χ (KuriharaTheta.proj_apply L cov.sub g)⟩
  rw [e₁]
  let _ := (X.point.evHom χ₁).toAlgebra
  have eW : ⇑(X.ρ.map (X.point.evHom χ₁)) = L.geo.tw L.geo.ι₀ χ := funext fun g => by rw [SeedLeadingForm.map_ρ, pr]; rfl
  have new : IsNew D.K L.T Q := lines.toIsNew
  have sub : L.T ⊆ T.S \ primes D.K Q := fun w m => ⟨cov.sub m, (new.disjoint L.level.stable · m)⟩
  have lev : IsLevel D.K.toSubgroup (T.S \ primes D.K Q) := ⟨T.level.toIsPrimeSet.diff (isPrimeSet_primes _ Q).stable, L.level.2.trans sub⟩
  have unr (g) (m : g ∈ inertiaOff D.K.toSubgroup L.T) : χ₁ (toTorus _ _ g) = 1 ∧ L.geo.ρ.map L.geo.ι₀ g = 1 :=
    ⟨by rw [pr, L.tor_unr g m, map_one], (congrArg L.geo.ι₀.mapMatrix ((L.geo.rep.mono L.geo.sub).unr g m)).trans (map_one _)⟩
  obtain ⟨v, hv, -⟩ := L.τ_mem
  have σ : Fin (Rep.half D.K (ZMod p)) ≃ Idx D := .symm <| Fintype.equivFinOfCardEq (α := L.site.Slot) <| by
    rw [PositionCondition.card_slot, Rep.half, PositionCondition.index_eq L.geo, Nat.mul_div_cancel_left _ two_pos, mul_comm]
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  obtain ⟨M, c', sum, lead⟩ := SeedLeadingForm.along X χ₁ rfl (ℓ := L.geo.rows L.geo.ι₀ Q) ⟨L.site.odd, L.geo.complex, lev, v, sub hv.1, hv.2 ∘ .inl⟩
    ⟨new.deep, fun i m => m.2 (new.isReps.mem i), new.inj⟩
    (Set.diff_union_of_subset (Set.iUnion_subset fun i => System.prime_subset T.level.stable (cov.mem i))) σ
    (fun i => unr _ (τ_mem_inertiaOff (new.deep i) (new.not_mem i)))
    (fun i => ⟨by rw [pr, (lines.frob i).1, map_one], L.geo.line _ (lines.frob i) C L.geo.ι₀ (NeZero.ne _).isUnit⟩) c
    fun k s m => ⟨comm k s m, (SeedLeadingForm.ρ_dec L.geo k.1.1 s).trans (congrArg Matrix.diagonal (funext fun i => SeedLeadingForm.ψ₀_comm (S := L.site) (b := (k.1.1, i)) (comm k s m)))⟩
  obtain ⟨tied, ac⟩ := SeedLeadingForm.exists_cocycles (K := D.K) (Q := Q) (ℓ := L.geo.rows L.geo.ι₀ Q) (Rep.PluckerModels.stable_tame lev) (by rw [eW]; exact SeedLeadingForm.no_inv Z cov clean eul) M (c' ∘ σ)
    (P := L.geo.IsSelmerCocycle L.geo.ι₀ χ Q (L.site.vec y)) fun h m z => SeedLeadingForm.sel L.geo clean (c := c) comm (fun b z m => (cut b z m).1)
      (eW ▸ SeedLeadingForm.mem_cocycles (X.point.isPoint_evHom χ₁) m.1) (fun g ⟨w, n, i⟩ => by
        by_cases t : w ∉ T.S
        · exact IsContCocycle.unr m.1 g ⟨w, t, i⟩
        obtain ⟨x, e⟩ := m.2 w ⟨⟨not_not.1 t, n ∘ .inr⟩, fun k => n (.inl (L.level.2 k))⟩
        obtain ⟨a, b⟩ := unr g ⟨w, n ∘ .inl, i⟩
        rw [e g (Place.mem_D.1 (w.I_le_D i)), MatRep.lin_apply, SeedLeadingForm.map_ρ, a, b]; simp)
      (σ.surjective.forall.2 fun k => (sum _ h).symm.trans (z k))
  exact ⟨_, tied, fun J a => ac J (by rw [eW]; exact a), fun l _ => lead l⟩

end ArtinSoluble.L.Multivectors.SeedGaloisForm
