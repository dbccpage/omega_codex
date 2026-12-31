import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Existence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.FieldConditions

set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField DworkFamily.St ArtinGalois.Data IntermediateField

noncomputable section
namespace ArtinGaloisProofs.DistinctTamePrimeChoice

def base (p : ℕ) (X : Fld) (e : ℕ → Qb) (n : ℕ) : Fld :=
  X ⊔ cyc (p ^ n) ⊔ IntermediateField.adjoin ℚ (e '' Set.Iic n)

theorem cyc_mono {p n m : ℕ} (h : n ≤ m) : cyc (p ^ n) ≤ cyc (p ^ m) :=
  IntermediateField.adjoin.mono _ _ _ fun z (hz : z ^ p ^ n = 1) =>
    show z ^ p ^ m = 1 by rw [← Nat.add_sub_cancel' h, pow_add, pow_mul, hz, one_pow]

theorem base_mono {p : ℕ} {X : Fld} {e : ℕ → Qb} : Monotone (base p X e) := fun _ _ h =>
  sup_le_sup (sup_le_sup_left (cyc_mono h) _)
    (IntermediateField.adjoin.mono _ _ _ (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem fd_cyc {e : ℕ} (he : 0 < e) : FiniteDimensional ℚ (cyc e) := by
  have : Finite {z : Qb | z ^ e = 1} :=
    ((Polynomial.nthRootsFinset e (1 : Qb)).finite_toSet.subset fun z hz =>
      (Polynomial.mem_nthRootsFinset he 1).2 hz).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem base_fd {p : ℕ} (hp : 0 < p) {X : Fld} (hX : FiniteDimensional ℚ X) (e : ℕ → Qb) (n : ℕ) :
    FiniteDimensional ℚ (base p X e n) := by
  have h1 := fd_cyc (pow_pos hp n)
  have h2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (e '' Set.Iic n)) := by
    have : Finite (e '' Set.Iic n) := ((Set.finite_Iic n).image e).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  unfold base
  infer_instance

theorem frob_eq {F N : Fld} [FiniteDimensional ℚ F] {P : Ideal Zb} [P.IsMaximal] (hI : Ine P ⊓ Gal F ≤ Gal N)
    {φ f : AbsGaloisRat} (hφ : IsFrob F P φ) (hf : IsFrob F P f) : φ⁻¹ * f ∈ Gal N := by
  have := CharactersWithLocalConditions.nf F
  refine hI (Subgroup.mem_inf.2 ⟨fun x => ?_, (Gal F).mul_mem ((Gal F).inv_mem hφ.1) hf.1⟩)
  have hD : φ ∈ CharactersWithLocalConditions.Dec P := CharactersWithLocalConditions.frob_Dec hφ
  show (φ⁻¹ * f) • x - x ∈ P
  rw [← CharactersWithLocalConditions.smul_mem_iff_of_Dec hD, smul_sub, mul_smul, smul_inv_smul]
  have := P.sub_mem (hf.2 x) (hφ.2 x)
  rwa [sub_sub_sub_cancel_right] at this

theorem one_prime (hC : CharactersWithLocalConditions.Chebotarev) {F N : Fld} (fF : FiniteDimensional ℚ F) (fN : FiniteDimensional ℚ N)
    (hFN : F ≤ N) (hst : ∀ g : AbsGaloisRat, ∀ x ∈ N, g x ∈ N) {g : AbsGaloisRat} (hg : g ∈ Gal F)
    (B : Finset ℕ) (hB : ∀ l ∈ B, l.Prime) :
    ∃ (P : Ideal Zb) (l : ℕ), P.IsMaximal ∧ l.Prime ∧ (l : Zb) ∈ P ∧ (∀ b ∈ B, (b : Zb) ∉ P) ∧
      ∀ f, IsFrob F P f → ∀ x ∈ N, f⁻¹ x = g x := by
  have gN : CharactersWithLocalConditions.GalOver F N := ⟨hFN, fun a _ h hh => CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, CharactersWithLocalConditions.mem_Gal.1 hh _ (hst a⁻¹ x hx), ← AlgEquiv.mul_apply,
      mul_inv_cancel]; rfl⟩
  obtain ⟨P, hP, hPB, hI, φ, hφ, hφN⟩ := hC F N fN gN g⁻¹ (inv_mem hg) B hB
  obtain ⟨l, hl, hlP⟩ := CharactersWithLocalConditions.exists_prime_under P
  refine ⟨P, l, hP, hl, hlP, hPB, fun f hf x hx => ?_⟩
  have h := mul_mem (inv_mem (frob_eq hI hφ hf)) hφN
  have e : f⁻¹ * g⁻¹ ∈ Gal N := by
    rwa [show (φ⁻¹ * f)⁻¹ * (φ⁻¹ * g⁻¹) = f⁻¹ * g⁻¹ by group] at h
  have e1 := CharactersWithLocalConditions.mem_Gal.1 e (g x) (hst g x hx)
  rw [← AlgEquiv.mul_apply, show f⁻¹ * g⁻¹ * g = f⁻¹ by group] at e1
  exact e1

theorem choose_distinct {κ : ℕ → Ideal Zb → Prop}
    (h : ∀ k, ∀ B : Finset ℕ, (∀ l ∈ B, l.Prime) → ∃ (P : Ideal Zb) (l : ℕ), P.IsMaximal ∧ l.Prime ∧ (l : Zb) ∈ P ∧
      (∀ b ∈ B, (b : Zb) ∉ P) ∧ κ k P) {p : ℕ} (hp : p.Prime) :
    ∃ (P : ℕ → Ideal Zb) (l : ℕ → ℕ), (∀ k, (P k).IsMaximal ∧ (l k).Prime ∧ (l k : Zb) ∈ P k ∧ (p : Zb) ∉ P k ∧ κ k (P k)) ∧
      ∀ j k, j < k → (l j : Zb) ∉ P k := by
  choose P l hP using h
  let S : ℕ → {B : Finset ℕ // p ∈ B ∧ ∀ l ∈ B, l.Prime} := fun k => Nat.rec
    ⟨{p}, by simp, by simp [hp]⟩ (fun i B => ⟨insert (l i B.1 B.2.2) B.1, Finset.mem_insert_of_mem B.2.1, by
      simpa using ⟨(hP i B.1 B.2.2).2.1, B.2.2⟩⟩) k
  have mono : Monotone fun k => (S k).1 := monotone_nat_of_le_succ fun k => Finset.subset_insert _ _
  refine ⟨fun k => P k (S k).1 (S k).2.2, fun k => l k (S k).1 (S k).2.2, fun k => ?_, fun j k hjk => ?_⟩
  · obtain ⟨a, b, c, d, e⟩ := hP k (S k).1 (S k).2.2
    exact ⟨a, b, c, d p (S k).2.1, e⟩
  · exact (hP k (S k).1 (S k).2.2).2.2.2.1 _ (mono (show j + 1 ≤ k from hjk) (Finset.mem_insert_self _ _))

theorem main (hC : CharactersWithLocalConditions.Chebotarev) (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
    (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (gs : Finset AbsGaloisRat)
    (hgs : ∀ g ∈ gs, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g ∧ General (p := p) d2.E g) :
    ∃ d11 : ReflectionTowerDatum d10, d11.gs = gs := by
  classical
  have hp : p.Prime := Fact.out
  have fF := ArtinGaloisProofs.B3setup.fd_F d9
  have fX : FiniteDimensional ℚ (d9.K ⊔ sqrtF (d2.l1 : ℚ) : Fld) := by
    have := ArtinGaloisProofs.B3setup.fd_k d2
    have := d1.fdL
    have := ArtinGaloisProofs.B3setup.finiteDimensional_sqrtField (d2.l1 : ℚ)
    have := fd_cyc (e := p) hp.pos
    show FiniteDimensional ℚ (d1.L ⊔ d2.k ⊔ d9.F ⊔ cyc p ⊔ sqrtF (d2.l1 : ℚ) : Fld)
    infer_instance
  set X : Fld := d9.K ⊔ sqrtF (d2.l1 : ℚ) with hXdef
  have hFX : d9.F ≤ X := (le_sup_right.trans le_sup_left).trans le_sup_left
  have : Countable Qb := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (by simp))
  obtain ⟨e, he⟩ := exists_surjective_nat Qb
  let Fn : ℕ → Fld := fun n => IntermediateField.normalClosure ℚ (base p X e n) Qb
  have hbase : ∀ n, base p X e n ≤ Fn n := fun n => IntermediateField.le_normalClosure _
  have hfd : ∀ n, FiniteDimensional ℚ (Fn n) := fun n => by
    have := base_fd hp.pos fX e n
    exact normalClosure.is_finiteDimensional ℚ (base p X e n) Qb
  have hst : ∀ n (g : AbsGaloisRat), ∀ x ∈ Fn n, g x ∈ Fn n := fun n g x hx => by
    have : Normal ℚ (Fn n) := normalClosure.normal ℚ (base p X e n) Qb
    have := (IntermediateField.normal_iff_forall_map_le'.1 this) g
    exact this ⟨x, hx, rfl⟩
  have hFn : ∀ n, d9.F ≤ Fn n := fun n => (hFX.trans (le_sup_left.trans le_sup_left)).trans (hbase n)
  obtain ⟨idx, hidx⟩ := exists_surjective_nat (Option ({g // g ∈ gs} × ℕ))
  let inv := Function.surjInv hidx
  obtain ⟨P, l, hPl, hd⟩ := choose_distinct (κ := fun k Q => ∀ g n, idx k = some (g, n) →
      ∀ f, IsFrob d9.F Q f → ∀ x ∈ Fn n, f⁻¹ x = g.1 x) (fun k B hB => by
    rcases hk : idx k with _ | ⟨g, n⟩
    · obtain ⟨Q, l, h1, h2, h3, h4, -⟩ := one_prime hC fF (hfd 0) (hFn 0) (hst 0) (one_mem _) B hB
      exact ⟨Q, l, h1, h2, h3, h4, fun g n h => by simp at h⟩
    · obtain ⟨Q, l, h1, h2, h3, h4, h5⟩ := one_prime hC fF (hfd n) (hFn n) (hst n) (hgs g.1 g.2).1.1 B hB
      refine ⟨Q, l, h1, h2, h3, h4, fun g' n' h => ?_⟩
      obtain ⟨rfl, rfl⟩ : g = g' ∧ n = n' := by simpa using h
      exact h5) hp
  let q : AbsGaloisRat → ℕ → Ideal Zb := fun g n => if h : g ∈ gs then P (inv (some (⟨g, h⟩, n))) else ⊥
  refine ⟨{ gs := gs, refl := hgs, Fn := Fn, fin := fun n => ⟨hfd n, hFn n, fun g _ => hst n g⟩,
            mono := ?_, exh := fun x => ?_, big := fun n => ?_, q := q, frob := ?_, dist := ?_ }, rfl⟩
  · intro a b hab
    refine IntermediateField.normalClosure_mono _ _ ?_
    exact base_mono hab
  · obtain ⟨n, rfl⟩ := he x
    exact ⟨n, hbase n ((le_sup_right : _ ≤ base p X e n)
      (IntermediateField.subset_adjoin _ _ ⟨n, Set.self_mem_Iic, rfl⟩))⟩
  · exact (le_sup_left : _ ≤ base p X e n).trans (hbase n)
  · intro g hg n
    obtain ⟨h1, -, -, h4, h5⟩ := hPl (inv (some (⟨g, hg⟩, n)))
    simp only [q, dif_pos hg]
    exact ⟨h1, h4, h5 ⟨g, hg⟩ n (Function.surjInv_eq hidx _)⟩
  · intro g hg g' hg' n n' hsame
    simp only [q, dif_pos hg, dif_pos hg'] at hsame
    have key : ∀ j k, LieOverSamePlace d9.F (P j) (P k) → ¬ j < k := fun j k hs hjk => by
      have h1 := (CharactersWithLocalConditions.nat_mem_under d9.F (P j) (l j)).2 (hPl j).2.2.1
      rw [show (P j).under (𝓞 d9.F) = (P k).under (𝓞 d9.F) from hs] at h1
      exact hd j k hjk ((CharactersWithLocalConditions.nat_mem_under d9.F (P k) (l j)).1 h1)
    have e1 : inv (some (⟨g, hg⟩, n)) = inv (some (⟨g', hg'⟩, n')) :=
      le_antisymm (not_lt.1 (key _ _ hsame.symm)) (not_lt.1 (key _ _ hsame))
    simpa using Function.injective_surjInv hidx e1

end ArtinGaloisProofs.DistinctTamePrimeChoice

theorem ArtinGalois.BNodes13.reflectionPrimesExistOfChebotarev_holds : ArtinGalois.BNodes13.ReflectionPrimesExistOfChebotarev := by
  unfold ArtinGalois.BNodes13.ReflectionPrimesExistOfChebotarev
  intro hC p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 gs hgs
  exact ArtinGaloisProofs.DistinctTamePrimeChoice.main hC p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 gs hgs
