import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.BaseChangeLifting
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.PadicHodgeTheory
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CyclicCharacter
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]
theorem unr_shift {L : SymmetricPowerDeduction.Loc} {φ : L.Par} {c} : Unr (shift c φ) ↔ Unr φ :=
  Multiset.forall_mem_map_iff
theorem exists_perm {α β : Type} [Fintype β] {f g : β → α}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : Equiv.Perm β, ∀ j, f j = g (e j) := by
  refine ⟨Equiv.ofFiberEquiv (f := f) (g := g) fun c => Fintype.equivOfCardEq ?_,
    fun j => (Equiv.ofFiberEquiv_map _ j).symm⟩
  have := congrArg (Multiset.count c) h
  simp only [Multiset.count_map, eq_comm (a := c)] at this
  rw [Fintype.card_subtype, Fintype.card_subtype]; exact this
theorem isUnramifiedSpecialParam_shift_iff {x : Pt} {n c} {φ : Par x} : T.IsUnramifiedSpecialParam x n (shift c φ) ↔ T.IsUnramifiedSpecialParam x n φ := by
  refine ⟨fun ⟨a, z, u, h⟩ => ⟨a, z - c, u, ?_⟩, fun ⟨a, z, u, h⟩ => ⟨a, z + c, u, by subst h; rfl⟩⟩
  obtain ⟨b, hb, e⟩ := Multiset.map_eq_singleton.1 h
  refine hb.trans (congrArg _ (Prod.ext (Prod.ext_iff.1 e).1 ?_))
  exact eq_sub_of_add_eq (Prod.ext_iff.1 e).2
theorem cyclotomicTwist_zero (R : Rep m (Ql l)) : twE R 0 = R := funext fun g => Units.ext (by simp [cyclotomicTwist_val₃])
theorem htOf_reg {k : Fld} (ι : Ql l ≃+* ℂ) {a : (k →+* ℂ) → Fin m → ℤ} (h : ∀ τ, Antitone (a τ)) (j) :
    (htOf ι a j).Nodup ∧ (htOf ι a j).card = m := by
  refine ⟨Finset.univ.nodup.map fun i i' e => ?_, by simp [htOf]⟩
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · have := h (ι.toRingHom.comp (j.comp (algebraMap k Qb))) h1.le
    have : (i : ℤ) < i' := by exact_mod_cast h1
    omega
  · exact h1
  · have := h (ι.toRingHom.comp (j.comp (algebraMap k Qb))) h1.le
    have : (i' : ℤ) < i := by exact_mod_cast h1
    omega
theorem anti_ext {a b : Fin m → ℤ} (ha : StrictAnti a) (hb : StrictAnti b)
    (e : Finset.univ.val.map a = Finset.univ.val.map b) : a = b := by
  refine (StrictAnti.range_inj ha hb).1 ?_
  ext x
  have : x ∈ Finset.univ.val.map a ↔ x ∈ Finset.univ.val.map b := by rw [e]
  simpa using this
theorem exists_ext (k : Fld) {L : Type} [Field L] [IsAlgClosed L] (τ : k →+* L) :
    ∃ j : Qb →+* L, j.comp (algebraMap k Qb) = τ := by
  let _ := τ.toAlgebra
  let j : Qb →ₐ[k] L := IsAlgClosed.lift
  exact ⟨j.toRingHom, RingHom.ext fun x => j.commutes x⟩
set_option linter.unusedSectionVars false
variable (K : GaloisRepresentationFacts) (P : GalP) (D : T.WeilDeligneFacts) (Q : PadicHodgeFacts)
include K in
theorem twistedParam_eq_shift (π : FC m) (R hR) : π.normalizedTwistParameter R hR = shift ((1 - (m : ℝ)) / 2) (π.par R hR) :=
  (K.parOps m (π.pt R hR) π.π).2.2.2.1
include K in
theorem sph_iff (π : FC m) (R hR) : (π.loc R hR).Sph ↔ Unr (π.par R hR) :=
  (K.parOps m (π.pt R hR) π.π).2.2.2.2.2.1
theorem st_iff (B : Bas) (hm : 0 < m) (π : FC m) (R hR) : IsSt (π.loc R hR) ↔ T.IsUnramifiedSpecialParam _ m (π.par R hR) :=
  ((B.recX (π.pt R hR)).2.1 m _ hm (B.locF _ m π.π _).1.1).1
include K P D
theorem unr_ne (hm : 0 < m) (π : C9 m) (h : (automorphicGaloisModel m).Pol π) (l : ℕ) [Fact l.Prime] (ι) (R : Ideal Zb)
    (hR : R.IsMaximal) (hl : (l : Zb) ∉ R) : (automorphicGaloisModel m).unr π R ↔ Unram π.1.k R (gen (π.1.r l ι)) := by
  have g := isGaloisRep_of_polarized K P hm h l ι
  have := D.unr l m (π.1.pt R hR) ι _ hl ((isRep_genericFibre g.rep).mono inf_le_right)
  rw [g.ne R hR hl, twistedParam_eq_shift K, unr_shift, ← sph_iff K] at this
  exact ⟨fun h => this.1 h.2, fun h => ⟨hR, this.2 h⟩⟩
theorem st_ne (B : Bas) (hm : 0 < m) (π : C9 m) (h : (automorphicGaloisModel m).Pol π) (l : ℕ) [Fact l.Prime] (ι) (R : Ideal Zb)
    (hR : R.IsMaximal) (hl : (l : Zb) ∉ R) : (automorphicGaloisModel m).st π R ↔ (automorphicGaloisModel m).sp l π.1.k R (π.1.r l ι) := by
  have g := isGaloisRep_of_polarized K P hm h l ι
  have := D.specialAwayFromL l m (π.1.pt R hR) ι _ hm hl (g.rep.mono inf_le_right)
  rw [g.ne R hR hl, twistedParam_eq_shift K, isUnramifiedSpecialParam_shift_iff, ← st_iff B hm] at this
  exact ⟨fun h => .inr ⟨hl, this.2 h.2⟩, fun h => ⟨hR, this.1 (h.resolve_left fun h => hl h.1).2⟩⟩
theorem type_iff_typeAt_away_from_l (hm : 0 < m) (π : C9 m) (h : (automorphicGaloisModel m).Pol π) (l : ℕ) [Fact l.Prime] (ι) (R : Ideal Zb)
    (q t θ) (hR : R.IsMaximal) (hl : (l : Zb) ∉ R) (ht : t.Prime) (ta : Tame R t θ) :
    (automorphicGaloisModel m).typ π R q θ ↔ TypeAt π.1.k R (π.1.r l ι) q (pull ι θ) := by
  have g := isGaloisRep_of_polarized K P hm h l ι
  have := D.typNe l m (π.1.pt R hR) ι _ _ _ q θ t ht.pos ta.2.1 hl (g.rep.mono inf_le_right)
    ((g.ne R hR hl).trans (twistedParam_eq_shift K _ _ _))
  exact ⟨fun h => this.1 h.2, fun h => ⟨hR, this.2 h⟩⟩
include Q
theorem pcr_iff_forall_par_eq_zero (hm : Odd m) {π : FC m} (h : π.Pol) (l : ℕ) [Fact l.Prime] (ι) (R hR) (hl : (l : Zb) ∈ R) :
    phD.IsPotentiallyCrystalline₂ π.k R (π.r l ι) ↔ ∀ a ∈ π.par R hR, a.1.2 = 0 := by
  obtain ⟨V, hV, e⟩ := P.b2 m π l ι R hR hm h hl
  refine ((Q.wd_cris m l _ R _ V hV).1.trans (D.n0 l m (π.pt R hR) ι V).1).trans ?_
  rw [e, twistedParam_eq_shift K]
  exact Multiset.forall_mem_map_iff
theorem unr_eq (B : Bas) (hm : Odd m) (π : C9 m) (h : (automorphicGaloisModel m).Pol π) (l : ℕ) [Fact l.Prime] (ι)
    (R : Ideal Zb) (hR : R.IsMaximal) (hl : (l : Zb) ∈ R) :
    (automorphicGaloisModel m).unr π R ↔ PadicHodge.cris m l π.1.k R (π.1.r l ι) := by
  refine ⟨fun u => ((isGaloisRep_of_polarized K P hm.pos h l ι).iw R hR hl (((B.recX (π.1.pt R hR)).2.1 m _ hm.pos
    (B.locF _ m π.1.π _).1.1).2 (.inr u.2))).2.2 u.2, fun c => ⟨hR, ?_⟩⟩
  obtain ⟨V, hV, e⟩ := P.b2 m π.1 l ι R hR hm (pol_of K h) hl
  have w := Q.wd_cris m l _ R _ V hV
  have := (D.n0 l m (π.1.pt R hR) ι V).2 (w.1.1 ⟨_, le_rfl, π.1.fd, c⟩) (w.2 c)
  rwa [e, twistedParam_eq_shift K, unr_shift, ← sph_iff K] at this
omit D in
theorem w0_iff (hm : 0 < m) (π : C9 m) (h : (automorphicGaloisModel m).Pol π) (l : ℕ) [Fact l.Prime] (ι) :
    (automorphicGaloisModel m).w0 π ↔ ∀ R : Ideal Zb, R.IsMaximal → (l : Zb) ∈ R → PadicHodge.eta m l π.1.k R (π.1.r l ι) := by
  have g := isGaloisRep_of_polarized K P hm h l ι
  have e0 : (Finset.univ.val.map fun i : Fin m => (0 : ℤ) + ((m : ℤ) - 1 - i)) =
      Finset.univ.val.map fun i : Fin m => (i.val : ℤ) := by
    conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    have := i.2
    simp [Fin.val_rev]; omega
  refine ⟨fun w R hR hl => ?_, fun H => ?_⟩
  · have := g.dR 0 w R hR hl
    unfold PadicHodge.eta
    convert this using 2
    exact e0.symm
  · obtain ⟨a, ha⟩ := π.2
    suffices a = 0 by subst this; exact ha
    funext τ
    obtain ⟨j, hj'⟩ := exists_ext π.1.k (ι.symm.toRingHom.comp τ)
    have hj : ι.toRingHom.comp (j.comp (algebraMap π.1.k Qb)) = τ := by
      rw [hj']; ext x; simp
    obtain ⟨R, hR, hl, i⟩ := Q.emb' l j
    have u := (Q.deRhamWeightsUnique m l _ R _ _ _ (g.dR a ha R hR hl) (H R hR hl) _ i).1
    rw [htOf, hj, ← e0] at u
    have := anti_ext (fun i i' h => by
      have := (ha τ).1 h.le; have : (i : ℤ) < i' := by exact_mod_cast h
      omega) (fun i i' h => by
      have : (i : ℤ) < i' := by exact_mod_cast h
      omega) u
    funext i; simpa using congrFun this i
theorem auxiliary_local_property (B : Bas) (hm : 0 < m) (π : C9 m) (h : (automorphicGaloisModel m).Pol π) (l : ℕ) [Fact l.Prime] (ι)
    (R : Ideal Zb) (hR : R.IsMaximal) (s : (automorphicGaloisModel m).st π R) (w : (l : Zb) ∈ R → (automorphicGaloisModel m).w0 π) :
    (automorphicGaloisModel m).sp l π.1.k R (π.1.r l ι) := by
  by_cases hl : (l : Zb) ∈ R
  · obtain ⟨⟨V, hV, e⟩, ss, -⟩ := (isGaloisRep_of_polarized K P hm h l ι).iw R hR hl (((B.recX (π.1.pt R hR)).2.1 m _ hm
      (B.locF _ m π.1.π _).1.1).2 (.inl s.2))
    obtain ⟨V', h'⟩ := (D.sp l m (π.1.pt R hR) ι V hm).2 (by
      rw [e, twistedParam_eq_shift K, isUnramifiedSpecialParam_shift_iff, ← st_iff B hm]; exact s.2)
    exact .inl ⟨hl, ss, (w0_iff K P Q hm π h l ι).1 (w hl) R hR hl, V, V', hV, h'⟩
  · exact (st_ne K P D B hm π h l ι R hR hl).1 s
theorem potCrystallineType_of_type_above_l (hm : Odd m) (l : ℕ) [Fact l.Prime] (π : C9 m) (h : (automorphicGaloisModel m).Pol π) (ι) (R : Ideal Zb) (q θ)
    (hR : R.IsMaximal) (hl : (l : Zb) ∈ R) (w : (automorphicGaloisModel m).w0 π) (t : (automorphicGaloisModel m).typ π R q θ) :
    PadicHodge.pct m l π.1.k R (π.1.r l ι) q (pull ι θ) := by
  obtain ⟨V, hV, e⟩ := P.b2 m π.1 l ι R hR hm (pol_of K h) hl
  obtain ⟨n0, X, hX⟩ := (D.typ l m (π.1.pt R hR) ι V _ _ q θ (e.trans (twistedParam_eq_shift K _ _ _))).1 t.2
  exact ⟨(Q.wd_cris m l _ R _ V hV).1.2 n0, (w0_iff K P Q hm.pos π h l ι).1 w R hR hl, V, X, hV, n0, hX⟩
omit D in
theorem dR_htOf_of_local_iso (hm : 0 < m) {π : FC m} (h : π.Pol) {ι a} (ha : π.π.Wt a) {k : Fld} (le : π.k ≤ k)
    (fd : FiniteDimensional ℚ k) {R : Ideal Zb} (hR : R.IsMaximal) (hl : (l : Zb) ∈ R) {ρ : Rep m (Ol l)}
    (r : IsRep (loc k R) ρ) (e : Iso (loc k R) (gen ρ) (gen (π.r l ι))) : PadicHodge.deRhamWithHodgeTateWeights m l k R ρ (htOf ι a) := by
  simpa using Q.deRhamRestrict m l _ k R _ ρ _ 0 le fd r (by rwa [cyclotomicTwist_zero])
    ((isGal P hm (.inl h) l ι).dR a ha R hR hl)
omit D in
theorem thorne_minimal_automorphy_lifting (T : LocalLiftingRing.T.ThorneConnectsRelationAgrees phD) (h2 : 2 ≤ m) (F E₀ : Fld) (l : ℕ) [Fact l.Prime] (ι) (R R' : Rep m (Ol l))
    (hm : Odd m) (hF : TR F) (hE : ImaginaryQuadratic E₀) (a : World.Adm F E₀ R) (a' : World.Adm F E₀ R')
    (au : (automorphicGaloisModel m).Auto F E₀ l ι R') (e : Iso (Gal (F ⊔ E₀)) (red R) (red R'))
    (ad : Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)))
    (s : ∀ Q : Ideal Zb, Q.IsMaximal → (automorphicGaloisModel m).simB l (F ⊔ E₀) Q R R') : (automorphicGaloisModel m).Auto F E₀ l ι R := by
  obtain ⟨π, h, i⟩ := au
  obtain ⟨-, -, hk, rc⟩ := (rc_iff K).1 h
  rw [auto_iff K hF hE]
  obtain ⟨w, hw⟩ := π.2
  exact P.minimalAutomorphyLifting₂ m F E₀ l ι R R' π.1 h2 (.inl hm) hF hE a.1 a.2.1 ad a.2.2 hk rc a'.1 i e fun S hS =>
    (T m l _ S R R').2 ⟨s S hS, fun hl => ⟨_, dR_htOf_of_local_iso K P Q hm.pos (.inl rc) hw hk.le (hk ▸ π.1.fd) hS hl
      (a'.1.mono inf_le_right) (i.mono inf_le_right), fun j _ => htOf_reg ι (fun τ => (hw τ).1) j⟩⟩
omit D in
theorem hodge_tate_weights_eq (hm : 0 < m) (F E₀ π lam) (l : ℕ) [Fact l.Prime] (ι) (k : Fld) (R : Ideal Zb) (χ)
    (h : (automorphicGaloisModel m).RC F E₀ π) (w : (ext m).wl π lam) (le : F ⊔ E₀ ≤ k) (fd : FiniteDimensional ℚ k)
    (hR : R.IsMaximal) (hl : (l : Zb) ∈ R) (s : (automorphicGaloisModel m).simB l k R (π.1.r l ι) (TensorProductLifting.dg χ)) (g)
    (hg : g ∈ Dec R) : ∃ e : Equiv.Perm (Fin m), ∀ j, PadicHodge.hw l R (χ j) g = lam (e j) + ((m : ℤ) - 1 - (e j).val) := by
  obtain ⟨-, -, hk, rc⟩ := (rc_iff K).1 h
  obtain ⟨-, -, -, -, M, d1, d2, -⟩ := s.2.2.2.2.2 hl
  have u := (Q.deRhamWeightsUnique m l _ R _ _ _ d1 (dR_htOf_of_local_iso K P Q hm (.inl rc) w (hk ▸ le) fd hR hl s.2.2.1
    (Iso.refl _ _)) _ ((Q.emb l R _ hR hl).2 ⟨g, hg, rfl⟩)).1
  rw [Q.hw m l k R χ M d2 g hg, htOf] at u
  exact exists_perm u
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]
theorem ch1 (hm : 0 < m) {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsRep H (TensorProductLifting.dg (n := m) fun _ => θ)) :
    IsRep H (TensorProductLifting.dg (n := 1) fun _ => θ) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => TensorProductLifting.isRep_diagonalCharacters_iff.1 h ⟨0, hm⟩
theorem unramifiedAlmostEverywhere_character (C : WeilDeligneTheory.T.ChrFin 1) {k : Fld} (fd : FiniteDimensional ℚ k) {θ : G → (Ol l)ˣ}
    (h : IsRep (Gal k) (TensorProductLifting.dg (n := 1) fun _ => θ)) : UnrAE k (gen (TensorProductLifting.dg (n := 1) fun _ => θ)) := by
  obtain ⟨N, fN, hN⟩ := C l k θ fd h
  obtain ⟨n, hn⟩ := ram_bound fN
  refine ⟨insert l (Finset.range (n + 1)), fun R hR o g hg => ?_⟩
  obtain ⟨p, hp, hpR⟩ := exists_prime_under R
  have : n < p := by
    by_contra h
    exact o p (by simp; omega) hp hpR
  have := hN R hR (o l (by simp) Fact.out) g ⟨hg.1, hn p hp this R hR hpR hg.1⟩
  simp [gen, TensorProductLifting.diagonalCharacters_eq_one_iff.2 fun _ => this]
theorem tw_val {A : Type} [CommRing A] (R : Rep m A) (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.tw R θ g).val = (θ g : A) • (R g).val := by
  simp [TensorProductLifting.tw, TensorProductLifting.diagonalCharacters_val₂, ← Matrix.smul_eq_diagonal_mul]
theorem gen_tw (R : Rep m (Ol l)) (θ : G → (Ol l)ˣ) (g : G) :
    (gen (TensorProductLifting.tw R θ) g).val = ((θ g : Ol l) : Ql l) • (gen R g).val := by
  ext i j; simp [gen, tw_val]
theorem rep_tw {H : Subgroup G} {R : Rep m (Ol l)} {θ : G → (Ol l)ˣ} (h : IsRep H R) (c : TensorProductLifting.IsCh H θ) :
    IsRep H (TensorProductLifting.tw R θ) :=
  ⟨fun a ha b hb => Units.ext (by
    rw [Units.val_mul, tw_val, tw_val, tw_val, h.1 a ha b hb, c.1 a ha b hb, Units.val_mul, Units.val_mul,
      smul_mul_smul_comm]), by simp only [gen_tw]; exact c.2.smul h.2⟩
theorem irr_tw {H : Subgroup G} {R : Rep m (Ol l)} (θ : G → (Ol l)ˣ) (h : Irr H (gen R)) :
    Irr H (gen (TensorProductLifting.tw R θ)) := fun V hV => h V fun g hg v hv => by
  have := hV g hg v hv
  rw [gen_tw, Matrix.smul_mulVec] at this
  exact (V.smul_mem_iff (by simp)).1 this
theorem two_half (m : ℕ) : 2 * ((m * m - m) / 2) = m * m - m := by
  refine Nat.mul_div_cancel' ?_
  rw [← Nat.mul_sub_one]; exact (Nat.even_mul_pred_self m).two_dvd
theorem proj_formula {A : Type} [CommRing A] {L M : Fld} {σ : Fin m → G} (hσ : ∀ j, σ j ∈ Gal L)
    {R w : Rep m A} {θ : G → Aˣ} (hR : IsHom (Gal L) R) (hw : TensorProductLifting.IsInd L M σ θ w) :
    ∃ X : GL (Fin (m * m)) A, IsIndN L M σ (TensorProductLifting.tw R θ) fun g => X * TensorProductLifting.tens R w g * X⁻¹ := by
  let B : (Fin m → GL (Fin m) A) → Matrix (Fin (m * m)) (Fin (m * m)) A := fun a =>
    Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal fun i => (a i).val)
  have hB : ∀ a b, B a * B b = B (a * b) := fun a b => by
    simp [B, Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
  have h1 : B 1 = 1 := by
    have : (fun i : Fin m => ((1 : Fin m → GL (Fin m) A) i).val) = 1 := rfl
    simp only [B, this, Matrix.blockDiagonal_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  let s : Fin m → GL (Fin m) A := fun i => R (σ i)
  refine ⟨⟨B s⁻¹, B s, by rw [hB, inv_mul_cancel, h1], by rw [hB, mul_inv_cancel, h1]⟩, fun g hg a i b j => ?_⟩
  have e : (TensorProductLifting.tens R w g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kroneckerMap (· * ·) (R g).val (w g).val) := rfl
  show (B s⁻¹ * (TensorProductLifting.tens R w g).val * B s) _ _ = _
  have : (B s⁻¹ * (TensorProductLifting.tens R w g).val * B s) (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      ((s i)⁻¹.val * (R g).val * (s j).val) a b * (w g).val i j := by
    simp only [B, e, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this, hw g hg, tw_val, hR _ (mul_mem (inv_mem (hσ i)) hg) _ (hσ j), hR _ (inv_mem (hσ i)) _ hg,
    hR.inv (hσ i)]
  split_ifs <;> simp [s, mul_comm]
variable (K : GaloisRepresentationFacts) (P : GalP) (D : T.WeilDeligneFacts) (Q : PadicHodgeFacts)
include K P Q
theorem automorphic_twist_iff (C : WeilDeligneTheory.T.ChrFin 1) (hm : Odd m) (F E₀ : Fld) (l : ℕ) [Fact l.Prime] (ι) (R : Rep m (Ol l)) (θ)
    (hF : TR F) (hE : ImaginaryQuadratic E₀) (a : World.Adm F E₀ R) (i : Irr (Gal (F ⊔ E₀)) (gen R))
    (c : TensorProductLifting.Ch (automorphicGaloisModel m) F E₀ θ) : (ext m).autE l ι F E₀ (TensorProductLifting.tw R θ) ↔ (automorphicGaloisModel m).Auto F E₀ l ι R := by
  obtain ⟨fd, _, _, h1, -⟩ := K.cmf F E₀ hF hE
  rw [auto_iff K hF hE]
  refine (P.automorphyTwist₂ m F E₀ l ι R θ _ hm.pos hF hE a.1 ((K.pol m l F E₀ R hF hE a.1.1).2 hm i a.2.1)
    (ch1 hm.pos c.rep) (unramifiedAlmostEverywhere_character C fd (ch1 hm.pos c.rep))
    (fun S hS hl => Q.potentiallyCrystallineCharacter m l _ S θ hm.pos (c.alg S hS hl)) fun x hx g hg => ?_).symm
  have := c.pol x (h1 x hx).1 (h1 x hx).2.1 g hg
  rwa [two_half, ← eq_inv_of_mul_eq_one_right (h1 x hx).2.2.symm.symm] at *
omit Q in
theorem automorphic_twist_of_tensor_induced (hp : m.Prime) (hm : Odd m) (F F' E₀ : Fld) (σ) (l : ℕ) [Fact l.Prime] (ι) (R w : Rep m (Ol l)) (θ)
    (hF : TR F) (hE : ImaginaryQuadratic E₀) (cy : TensorProductLifting.Cyc m F F' E₀ σ) (a : World.Adm F E₀ R)
    (i : Irr (Gal (F' ⊔ E₀)) (gen R)) (c : TensorProductLifting.Ch (automorphicGaloisModel m) F' E₀ θ) (hw : TensorProductLifting.IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w)
    (au : (automorphicGaloisModel (m * m)).Auto F E₀ l ι (TensorProductLifting.tens R w)) : (ext m).autE l ι F' E₀ (TensorProductLifting.tw R θ) := by
  obtain ⟨X, hX⟩ := proj_formula cy.mem a.1.1 hw
  obtain ⟨π, hk, p, e⟩ := (auto_iff K hF hE).1 au
  exact P.automorphyInduction₂ m m F F' E₀ σ l ι _ _ hp hm hm hF hE cy (rep_tw (a.1.mono (gal_anti cy.le))
    (TensorProductLifting.isRep_diagonalCharacters_iff.1 c.rep ⟨0, hm.pos⟩)) (irr_tw θ i) hX
    ⟨π, hk, p, (Iso.gen ⟨X, fun _ _ => rfl⟩).symm.trans e⟩
include D
theorem lev (sy : ∀ k R (a b : Rep m (Ol l)), LocalLiftingRing.simB phD m l k R a b → LocalLiftingRing.simB phD m l k R b a)
    (hm : Odd m) (F E₀ : Fld) (ι) (π : C9 m) (T : Finset (Ideal Zb)) (ρ : Ideal Zb → Rep m (Ol l))
    (h : (automorphicGaloisModel m).RC F E₀ π) (u : ∀ R : Ideal Zb, R.IsMaximal → Ine R ⊓ Gal F ≤ Gal E₀)
    (hl : 2 * (m + 1) < l) (z : NoZeta l (F ⊔ E₀))
    (pd : ∀ R : Ideal Zb, R.IsMaximal → (l : Zb) ∈ R → LocalLiftingRing.pd phD m l (F ⊔ E₀) R (π.1.r l ι))
    (i : Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red (π.1.r l ι)))
    (t1 : ∀ R ∈ T, R.IsMaximal ∧ SplitAt R F E₀) (t2 : ∀ R ∈ T, ∀ R' ∈ T, Same F R R' → R = R')
    (t3 : ∀ R : Ideal Zb, R.IsMaximal → ((l : Zb) ∈ R ∨ ¬ (automorphicGaloisModel m).unr π R) → ∃ R' ∈ T, Same F R' R)
    (t4 : ∀ R ∈ T, IsRep (loc (F ⊔ E₀) R) (ρ R) ∧ Iso (loc (F ⊔ E₀) R) (red (ρ R)) (red (π.1.r l ι)) ∧
      ((l : Zb) ∈ R → LocalLiftingRing.pd phD m l (F ⊔ E₀) R (ρ R))) :
    ∃ π' : C9 m, (automorphicGaloisModel m).RC F E₀ π' ∧ Iso (Gal (F ⊔ E₀)) (red (π'.1.r l ι)) (red (π.1.r l ι)) ∧
      (∀ R : Ideal Zb, R.IsMaximal → (∀ R' ∈ T, ¬ Same F R' R) → (automorphicGaloisModel m).unr π' R) ∧
      ∀ R ∈ T, LocalLiftingRing.simB phD m l (F ⊔ E₀) R (π'.1.r l ι) (ρ R) := by
  obtain ⟨hF, hE, hk, rc⟩ := (rc_iff K).1 h
  obtain ⟨π', hk', rc', e, un, s⟩ := P.changeOfWeightAndLevel₂ m F E₀ l ι π.1 T ρ hm.pos hF hE hl z hk rc
    (fun R hR hl => ⟨(pcr_iff_forall_par_eq_zero K P D Q hm (.inl rc) l ι R hR hl).1 (by
      obtain ⟨-, -, -, -, ⟨k', a, b, c⟩, -⟩ := pd R hR hl
      exact ⟨k', hk ▸ a, b, c.1⟩), hk ▸ pd R hR hl⟩) i t1 t2 (fun R hR n => by
      have n1 : (l : Zb) ∉ R := fun h => (t3 R hR (.inl h)).elim fun R' h => n R' h.1 h.2
      have n2 : (automorphicGaloisModel m).unr π R := by
        by_contra h; exact (t3 R hR (.inr h)).elim fun R' h => n R' h.1 h.2
      exact ⟨n1, hk ▸ ((unr_ne K P D hm.pos π (.inl ⟨_, _, h⟩) l ι R hR n1).1 n2).red, u R hR⟩) t4
  exact ⟨⟨π', rc'.2.1⟩, (rc_iff K).2 ⟨hF, hE, hk', rc'⟩, e, fun R hR n => ⟨hR, un R hR n⟩,
    fun R hR => sy _ _ _ _ (s R hR)⟩
theorem fontaineLaffaille_potDiagonalisable (B : Bas) (pd : TensorProductLifting.PD (automorphicGaloisModel m)) (hm : Odd m) (π : C9 m) (h : (automorphicGaloisModel m).Pol π) (ι)
    (R : Ideal Zb) (hR : R.IsMaximal) (hl : (l : Zb) ∈ R) (u : (automorphicGaloisModel m).unr π R) :
    LocalLiftingRing.pd phD m l π.1.k R (π.1.r l ι) := by
  have g := isGaloisRep_of_polarized K P hm.pos h l ι
  have r := g.rep.mono (inf_le_right (a := Dec R))
  have c := (unr_eq K P D Q B hm π h l ι R hR hl).1 u
  obtain ⟨k', a, b, d⟩ := pd l π.1.k R _ π.1.fd hR hl r ⟨_, le_rfl, π.1.fd, c⟩
  obtain ⟨w, hw⟩ := π.2
  exact ⟨π.1.fd, hR, hl, r, ⟨k', a, b, Q.cris_res m l _ k' R _ _ a b
    (r.mono (inf_le_inf_left _ (gal_anti a))) (.refl _ _) c, d⟩, _, g.dR w hw R hR hl,
    fun j _ => htOf_reg ι (fun τ => (hw τ).1) j⟩
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]
section
variable {F : Type} [Field F] [NumberField F]
theorem isConj_refl (π : Cusp F (Fin m)) : IsConj (RingEquiv.refl F) π π :=
  ⟨ContinuousMulEquiv.refl _, ⟨fun _ => rfl, RingEquiv.refl _, continuous_id, fun _ => rfl, fun _ => rfl⟩,
    (Submodule.map_id _).symm⟩
theorem isConj_cuspConj (B : Bas) (π : Cusp F (Fin m)) (σ : F ≃+* F) : IsConj σ (π.cj σ) π := by
  have h := ((B.conj F F σ m).2 π).exists
  rw [Cusp.cj, dif_pos h]; exact h.choose_spec
theorem weight_of_embeddingParam_eq (K : GaloisRepresentationFacts) {F' : Type} [Field F'] [NumberField F'] {π : Cusp F (Fin m)} {π' : Cusp F' (Fin m)}
    (f : (F' →+* ℂ) → (F →+* ℂ)) (h : ∀ τ, pz (π'.parameterAtEmbedding τ) = pz (π.parameterAtEmbedding (f τ))) {a} (w : π.Wt a) :
    π'.Wt fun τ => a (f τ) := fun τ => ⟨(w _).1, by
  rw [((K.wtOps F' m π').1 τ).1, h, ← ((K.wtOps F m π).1 _).1, (w _).2]⟩
end
theorem max_smul (g : G) {R : Ideal Zb} (h : R.IsMaximal) : (g • R).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)
theorem conj_gal' (K : GaloisRepresentationFacts) {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) {s : G} (hs : s ∈ Gal F) (g : G) :
    g ∈ Gal (F ⊔ E₀) ↔ s * g * s⁻¹ ∈ Gal (F ⊔ E₀) := conj_gal K hF hE hs g
variable (K : GaloisRepresentationFacts) (B : Bas)
include K B
theorem par_same {F E₀ : Fld} {π : C9 m} (h : (automorphicGaloisModel m).RC F E₀ π) {g : G} (hg : g ∈ Gal F) (R hR hR') :
    (∀ x, x ∈ Gal π.1.k ↔ g * x * g⁻¹ ∈ Gal π.1.k) ∧
    (g ∈ Gal E₀ → π.1.par (g • R) hR' = resP (π.1.pt R hR) (π.1.pt _ hR') g (π.1.par R hR)) ∧
    (g ∉ Gal E₀ → π.1.par (g • R) hR' = resP (π.1.pt R hR) (π.1.pt _ hR') g (dualP (π.1.par R hR))) := by
  obtain ⟨hF, hE, hk, cm, -, rc⟩ := (rc_iff K).1 h
  obtain ⟨_, _, _, -, -, -, -, hc⟩ := K.cmf F E₀ hF hE
  obtain ⟨⟨k, fd, π⟩, ra⟩ := π
  obtain rfl : k = F ⊔ E₀ := hk
  refine ⟨conj_gal' K hF hE hg, fun h => ?_, fun h => ?_⟩
  · exact (K.parOps m (ptP _ fd R hR) π).2.2.2.2.2.2 (ptP _ fd _ hR') g (RingEquiv.refl _) π rfl
      (fun a => ((mem_Gal_sup.2 ⟨hg, h⟩) a).symm) (isConj_refl π)
  · have := (K.parOps m (ptP _ fd R hR) _).2.2.2.2.2.2 (ptP _ fd _ hR') g
      (IsCMField.complexConj ↥(F ⊔ E₀)).toRingEquiv π rfl (hc g hg h)
      (isConj_cuspConj B π (IsCMField.complexConj ↥(F ⊔ E₀)).toRingEquiv)
    refine this.trans (congrArg _ ?_)
    exact (congrArg (Cusp.par (ptP _ fd R hR)) rc).trans (K.parOps m (ptP _ fd R hR) π).1
variable (D : T.WeilDeligneFacts)
include D
theorem unr_same (F E₀ π R R') (h : (automorphicGaloisModel m).RC F E₀ π) (s : Same F R R') (u : (automorphicGaloisModel m).unr π R) :
    (automorphicGaloisModel m).unr π R' := by
  obtain ⟨g, hg, rfl⟩ := s
  obtain ⟨hR, u⟩ := u
  have hR' : (g • R).IsMaximal := max_smul g hR
  obtain ⟨c, a, b⟩ := par_same K B h hg R hR hR'
  rw [sph_iff K] at u
  refine ⟨hR', (sph_iff K _ _ _).2 ?_⟩
  by_cases e : g ∈ Gal E₀
  · rw [a e]; exact (D.trans _ _ g _ rfl c).1 u
  · rw [b e]; exact (D.trans _ _ g _ rfl c).1 ((D.dual _ _).1 u)
theorem st_same (hm : 0 < m) (F E₀ π R R') (h : (automorphicGaloisModel m).RC F E₀ π) (s : Same F R R') (u : (automorphicGaloisModel m).st π R) :
    (automorphicGaloisModel m).st π R' := by
  obtain ⟨g, hg, rfl⟩ := s
  obtain ⟨hR, u⟩ := u
  have hR' : (g • R).IsMaximal := max_smul g hR
  obtain ⟨c, a, b⟩ := par_same K B h hg R hR hR'
  rw [st_iff B hm] at u
  refine ⟨hR', (st_iff B hm _ _ _).2 ?_⟩
  by_cases e : g ∈ Gal E₀
  · rw [a e]; exact (D.trans _ _ g _ rfl c).2.1 _ u
  · rw [b e]; exact (D.trans _ _ g _ rfl c).2.1 _ ((D.dual _ _).2.1 _ u)
theorem type_smul_conj (F E₀ π R q θ g) (h : (automorphicGaloisModel m).RC F E₀ π) (hg : g ∈ Gal F) (u : (automorphicGaloisModel m).typ π R q θ) :
    (g ∈ Gal E₀ → (automorphicGaloisModel m).typ π (g • R) q fun x => θ (g⁻¹ * x * g)) ∧
    (g ∉ Gal E₀ → (automorphicGaloisModel m).typ π (g • R) q fun x => (θ (g⁻¹ * x * g))⁻¹) := by
  obtain ⟨hR, u⟩ := u
  have hR' : (g • R).IsMaximal := max_smul g hR
  obtain ⟨c, a, b⟩ := par_same K B h hg R hR hR'
  refine ⟨fun e => ⟨hR', ?_⟩, fun e => ⟨hR', ?_⟩⟩
  · rw [a e]; exact (D.trans _ _ g _ rfl c).2.2.2 _ _ _ u
  · rw [b e]; exact (D.trans _ _ g _ rfl c).2.2.2 _ _ _ ((D.dual _ _).2.2 _ _ _ u)
omit D B in
theorem unr_ae (π : C9 m) : ∃ S : Finset ℕ, ∀ R : Ideal Zb, R.IsMaximal → Off S R → (automorphicGaloisModel m).unr π R :=
  (K.satGal.1 m π.1).mono fun _ hR h => ⟨hR, (h hR).1⟩
omit D B in
theorem w0_wt (hm : 0 < m) (π : C9 m) (w : (automorphicGaloisModel m).w0 π) : (automorphicGaloisModel m).wt π = m - 1 := by
  refine IsGreatest.csSup_eq ⟨⟨0, Classical.arbitrary _, ⟨0, hm⟩, ⟨m - 1, by omega⟩, w, by simp⟩, ?_⟩
  rintro d ⟨a, τ, i, j, ha, e⟩
  obtain rfl := (K.wtOps _ m π.1.π).2.1 _ _ ha w
  have := j.2
  simp at e; omega
variable (P : GalP)
include P
theorem other_prime {R : Ideal Zb} (hR : R.IsMaximal) : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ R := by
  by_cases h : ((2 : ℕ) : Zb) ∈ R
  · refine ⟨3, Nat.prime_three, fun h' => hR.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
    simpa [show (3 : Zb) - 2 = 1 by norm_num] using R.sub_mem h' h
  · exact ⟨2, Nat.prime_two, h⟩
theorem act_rc (io : ∀ (l : ℕ) [Fact l.Prime], Nonempty (Ql l ≃+* ℂ)) (hm : 0 < m) (σ F E₀ π)
    (h : (automorphicGaloisModel m).RC F E₀ π) : (automorphicGaloisModel m).RC F E₀ ((automorphicGaloisModel m).act σ π) ∧
    (∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), Iso (Gal (F ⊔ E₀)) (gen ((automorphicGaloisModel m).r π l ι))
      (gen ((automorphicGaloisModel m).r ((automorphicGaloisModel m).act σ π) l (ι.trans σ)))) ∧
    ((automorphicGaloisModel m).w0 π → (automorphicGaloisModel m).w0 ((automorphicGaloisModel m).act σ π)) ∧ ∀ R, ((automorphicGaloisModel m).unr π R →
      (automorphicGaloisModel m).unr ((automorphicGaloisModel m).act σ π) R) ∧ ((automorphicGaloisModel m).st π R → (automorphicGaloisModel m).st ((automorphicGaloisModel m).act σ π) R) ∧
      ∀ q θ, (automorphicGaloisModel m).typ π R q θ → (automorphicGaloisModel m).typ ((automorphicGaloisModel m).act σ π) R q
        fun x => Units.map σ.toRingHom.toMonoidHom (θ x) := by
  obtain ⟨π', a, ra, e⟩ := act_spec P σ π
  obtain ⟨hF, hE, hk, rc⟩ := (rc_iff K).1 h
  generalize (automorphicGaloisModel m).act σ π = ρ at e ⊢
  obtain ⟨ρ, _⟩ := ρ
  obtain rfl : ρ = _ := e
  let ρ : C9 m := ⟨⟨π.1.k, π.1.fd, π'⟩, ra⟩
  have fr : ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), HasFr π.1.k (ι.trans σ) (gen (π.1.r l ι)) ρ.1.sat :=
    fun l _ ι => by
    have g := isGaloisRep_of_polarized K P hm (.inl ⟨_, _, h⟩) l ι
    exact (K.fr m l _ _ _ _ π.1.fd (isRep_genericFibre g.rep) ((K.fr m l _ ι _ _ π.1.fd (isRep_genericFibre g.rep)
      (g.fr K)).2.2.2.2.2.2.2 σ)).2.1 _ (((K.satOps m _ π.1.fd π.1.π).2.2.2.2.1 _ π' a.1).mono fun _ _ h => h.symm)
  have rc' : ρ.1.IsRegularAlgebraicConjSelfDualCM := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨ι⟩ := io 2
    have g := isGaloisRep_of_polarized K P hm (.inl ⟨_, _, h⟩) 2 ι
    obtain ⟨s, hs, hs'⟩ := exists_cc hF hE
    obtain ⟨X, hX⟩ := polar_r K P hm h 2 ι s hs hs'
    refine racsdc_of_sat K hF hE hm hk ra hs hs' (fr_pol K (hk ▸ π.1.fd) (hk ▸ isRep_genericFibre g.rep) (hk ▸ fr 2 ι)
      (conj_gal' K hF hE hs) _ X fun g hg => ?_)
    rw [← Nat.cast_pred hm, zpow_natCast]; exact hX g hg
  have h' : (automorphicGaloisModel m).RC F E₀ ρ := (rc_iff K).2 ⟨hF, hE, hk, rc'⟩
  have iso : ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
      Iso (Gal π.1.k) (gen (π.1.r l ι)) (gen (ρ.1.r l (ι.trans σ))) := fun l _ ι =>
    have g := isGaloisRep_of_polarized K P hm (.inl ⟨_, _, h⟩) l ι
    iso_r K P (π := ρ.1) hm (.inl (.inl rc')) (isRep_genericFibre g.rep) g.ss (fr l ι)
  refine ⟨h', fun l _ ι => hk ▸ iso l ι, fun w => a.2 0 w, fun R => ?_⟩
  by_cases hR : R.IsMaximal
  swap
  · exact ⟨fun u => (hR u.1).elim, fun u => (hR u.1).elim, fun _ _ u => (hR u.1).elim⟩
  obtain ⟨l, hl, nl⟩ := other_prime K B D P hR
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ := io l
  have g := isGaloisRep_of_polarized K P hm (.inl ⟨_, _, h⟩) l ι
  have g' := isGaloisRep_of_polarized K P hm (.inl ⟨_, _, h'⟩) l (ι.trans σ)
  have e1 := (g.ne R hR nl).trans (twistedParam_eq_shift K _ _ _)
  have e2 := (D.iso l m (π.1.pt R hR) (ι.trans σ) _ _ nl ((isRep_genericFibre g.rep).mono inf_le_right)
    ((iso l ι).mono inf_le_right)).trans ((g'.ne R hR nl).trans (twistedParam_eq_shift K _ _ _))
  refine ⟨fun u => (unr_ne K P D hm ρ (.inl ⟨_, _, h'⟩) l (ι.trans σ) R hR nl).2 ((iso l ι).unram
    ((unr_ne K P D hm π (.inl ⟨_, _, h⟩) l ι R hR nl).1 u)), fun u => ⟨hR, ?_⟩,
    fun q θ u => ⟨hR, D.aut l m (π.1.pt R hR) ι σ _ _ _ _ q θ e1 e2 u.2⟩⟩
  have s1 := (D.specialAwayFromL l m (π.1.pt R hR) ι _ hm nl (g.rep.mono inf_le_right)).2 (by
    rw [e1, isUnramifiedSpecialParam_shift_iff, ← st_iff B hm]; exact u.2)
  have s2 := (D.specialAwayFromL l m (π.1.pt R hR) (ι.trans σ) _ hm nl (g.rep.mono inf_le_right)).1 s1
  rw [e2, isUnramifiedSpecialParam_shift_iff] at s2
  exact (st_iff B hm ρ.1 R hR).2 s2
theorem isPure_frobenius_monodromy_galoisRep (hm : 0 < m) (F E₀ π) (h : (automorphicGaloisModel m).RC F E₀ π) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
    (R : Ideal Zb) (φ) (hR : R.IsMaximal) (hl : (l : Zb) ∉ R) (f : IsFrob (F ⊔ E₀) R φ) :
    ∃ (N : Matrix (Fin m) (Fin m) (Ql l)) (t : G → Ql l) (w : ℝ), IsNilpotent N ∧
      (∀ σ ∈ Ine R ⊓ Gal (F ⊔ E₀), ∃ (g : Matrix (Fin m) (Fin m) (Ql l)) (n : ℕ), 0 < n ∧ g ^ n = 1 ∧
        Commute g N ∧ (gen (π.1.r l ι) σ).val = g * IsNilpotent.exp (t σ • N)) ∧
      (∃ σ ∈ Ine R ⊓ Gal (F ⊔ E₀), t σ ≠ 0) ∧
      N * (gen (π.1.r l ι) φ⁻¹).val = (GaloisComparison.qq (F ⊔ E₀) R : Ql l) • ((gen (π.1.r l ι) φ⁻¹).val * N) ∧
      ResidualImage.IsPure (GaloisComparison.qq (F ⊔ E₀) R) (Matrix.toLin' ((gen (π.1.r l ι) φ⁻¹).val.map ι))
        (Matrix.toLin' (N.map ι)) w := by
  have g := isGaloisRep_of_polarized K P hm (.inl ⟨_, _, h⟩) l ι
  have hk : π.1.k = F ⊔ E₀ := h.2.2.1
  obtain ⟨w, hw⟩ := g.pure
  rw [← hk] at f ⊢
  exact D.pure l m (π.1.pt R hR) ι _ _ φ hl ((isRep_genericFibre g.rep).mono inf_le_right)
    (by rw [g.ne R hR hl]; exact hw R hR hl) f
end AutomorphicRepresentationsGL
end
end
