import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.UniversalComplex
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {Λ L : Type} [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] [Algebra ℤ_[p] Λ] [Field L]

theorem finrank_genEig_le [IsNoetherianRing A] {ι L' : Type} [Field L'] {Y : ArtinAllFields.OperatorCalculus.Cx A} {u r} (h : Betti u Y r) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i))
    {T : ι → (Y ⟶ Y)} (c : ∀ a b, ArtinAllFields.OperatorCalculus.Htpy (T a ≫ T b) (T b ≫ T a)) (t : ι → A) {f : A →+* L} {g : A →+* L'} (hu : g u ≠ 0) (le : RingHom.ker f ≤ RingHom.ker g) (k) :
    Module.finrank L (genEig _ ((ArtinAllFields.OperatorCalculus.tens f).cx.map ∘ T) (f ∘ t) k) ≤ Module.finrank L' (genEig _ ((ArtinAllFields.OperatorCalculus.tens g).cx.map ∘ T) (g ∘ t) k) :=
  HomotopyMultiplicities.muAt_le (T := T) h bd (fun a b => HomotopyCategory.eq_of_homotopy _ _ (c a b).some) t hu le k

theorem HomotopyMultiplicities.exists_field (𝔭 : Ideal A) [𝔭.IsPrime] : ∃ (L : Type) (_ : Field L) (f : A →+* L), RingHom.ker f = 𝔭 :=
  ⟨𝔭.ResidueField, inferInstance, _, 𝔭.ker_algebraMap_residueField⟩

namespace Num

theorem mu_level {𝒜} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {x : StageRingProduct R →+* L} (ae : FactorsThroughGerm x) {S' : F.Lev} {y : Datum N (StageRingProduct R) S} {y' : Datum N (StageRingProduct R) S'} (ok : y.Ok) (ok' : y'.Ok)
    (ex : y'.Extends y) (w : D.ordWild y' = D.ordWild y) {κ : Type} (ι : κ → F.Prime × ℕ) (off : ∀ a, (ι a).1 ∉ S'.primes) (t k) :
    HomotopyMultiplicities.mu (fun a => D.sop 𝒜 x y' (D.hecke N S' R (ι a).1 (ι a).2)) t k ≤ ∑ j ∈ .range (Nat.card ({v : Tame S' // v.1.1 ∉ S.primes} × Fin N) + 1),
      (Nat.card ({v : Tame S' // v.1.1 ∉ S.primes} × Fin N)).choose j * HomotopyMultiplicities.mu (fun a => D.sop 𝒜 x y (D.hecke N S R (ι a).1 (ι a).2)) t (k + j) := by
  have key {J : Type} [Fintype J] {X : ArtinAllFields.OperatorCalculus.Cx L} {Z : Kos J (ModuleCat.{0} L)} (e : X ≅ kos.obj Z) (a : κ → (X ⟶ X)) (b : κ → (Z.C ⟶ Z.C))
      (h : ∀ i, ∃ t : Z ⟶ Z, t.1 = b i ∧ a i ≫ e.hom = e.hom ≫ kos.map t) (c : HomotopyMultiplicities.Comm b) (r : ∃ r, Betti ((1 : ℕ) : L) Z.C r) :
      HomotopyMultiplicities.mu a t k ≤ ∑ j ∈ .range (Nat.card J + 1), (Nat.card J).choose j * HomotopyMultiplicities.mu b t (k + j) := by
    choose T h1 h2 using h
    obtain rfl : (fun i => (T i).1) = b := funext h1
    rw [Nat.cast_one] at r
    rw [Nat.card_eq_fintype_card, (HomotopyMultiplicities.Conj.like (a := a) (b := fun i => kos.map (T i)) ⟨e, h2⟩).mu]
    exact HomotopyMultiplicities.mu_kos r (fun i j => Subtype.ext (c i j)) t k
  have P (a) : D.op x 𝒜 (D.push S (R' := R) (fun _ => .id _) (D.hecke N S' R (ι a).1 (ι a).2)) = D.op x 𝒜 (D.hecke N S R (ι a).1 (ι a).2) :=
    patchOp_congr _ _ _ _ _ _ _ ae (Pat.eventually_stageUltrafilter_iff.2 (.of_forall fun _ => (D.mem_lev S' (ι a).1).mono fun m h =>
      Oper.push_hecke _ (D.lev_mono S ex.le m) (D.isLev _ _) (D.isLev _ _) _ (mt h.1 (off a)) _))
  obtain ⟨_, e, h⟩ := D.change_level ok ae h𝒜 ok' ex (IsFin.isTower .ord ok)
  have := key e (fun a => (D.op x 𝒜 (D.hecke N S' R (ι a).1 (ι a).2)).app _) (fun a => (D.op x 𝒜 (D.hecke N S R (ι a).1 (ι a).2)).app _)
    (fun a => by rw [← P]; exact h _) (fun _ _ => D.op_hecke_comm 𝒜 x _ _ _) (IsFin.betti .ord ok ae h𝒜)
  exact (congrArg (fun V => HomotopyMultiplicities.mu (fun a => (D.op x 𝒜 (D.hecke N S' R (ι a).1 (ι a).2)).app ((D.sharp y').obj V)) t k) w).trans_le this

variable {𝒜 : ℕ → Set (Pos D.K)} {V V' : Set F.Prime} {e : Eig N S Λ} {𝔭 𝔮 : Ideal Λ} [𝔭.IsPrime] [𝔮.IsPrime] {k : ℤ}
  (dp : S.IsDeep) (hp : ¬ IsUnit (p : Λ)) (sm : e.Small)
include dp hp sm

section
variable (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤)
include h𝒜

theorem mult_eq [IsLocalRing A] [IsNoetherianRing A] {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x) {y : Datum N (StageRingProduct R) S} (ok : y.Ok) {B : Type} [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] (a : A →+* B) (b : Λ →+* B) [IsLocalHom a] [IsLocalHom b] (same : (y.map (a.comp x)).Same (e.map b).toDatum) (f : B →+* L) :
    Module.finrank L (D.heckePart V (D.sop 𝒜 ((f.comp a).comp x) y) (e.map (f.comp b)).hecke k) = D.mult 𝒜 V e (RingHom.ker (f.comp b)) k := by
  obtain ⟨Y, T, m⟩ := D.exists_model h𝒜 dp hp sm
  rw [m.mult_eq, RingHom.comp_assoc x]
  simp only [HomotopyMultiplicities.muAt, ← Polynomial.coeff_map]
  exact ((m.like b ((factorsThroughGerm_of_isLim l).comp a) ok same f).comp fun a : (V \ S.primes : Set _) × ℕ => (a.1.1, a.2)).mu _ k

theorem mult_map [IsLocalRing A] [IsNoetherianRing A] [Algebra ℤ_[p] A] (f : Λ →+* A) [IsLocalHom f] {e' : Eig N S A} (same : e'.Same (e.map f).toDatum)
    (hk : ∀ v ∈ V, v ∉ S.primes → e'.hecke v = (e.hecke v).map f) (𝔯 : Ideal A) [𝔯.IsPrime] (sm' : e'.Small) :
    D.mult 𝒜 V e' 𝔯 k = D.mult 𝒜 V e (𝔯.comap f) k := by
  obtain ⟨U, _, _, _, u, h⟩ := exists_univ N S
  obtain ⟨ξ, l⟩ := h.exists_lim
  obtain ⟨g, a⟩ := h.ex hp sm
  obtain ⟨L, _, r, rfl⟩ := HomotopyMultiplicities.exists_field 𝔯
  rw [RingHom.comap_ker, D.mult_univ h𝒜 dp hp sm h l a, D.mult_univ h𝒜 dp (fun k => hp (.of_map f _ (by rwa [map_natCast]))) sm' h l (g := f.comp g)
    ((a.map f).trans (.symm ⟨fun i a => congrArg _ (same.δ i a), congrFun₂ same.η⟩)), same.s]
  have (a : (V \ S.primes : Set _) × ℕ) : r ((e'.hecke a.1).coeff a.2) = r.comp f ((e.hecke a.1).coeff a.2) := by
    rw [hk _ a.1.2.1 a.1.2.2, Polynomial.coeff_map]; rfl
  rw [funext this, RingHom.comp_assoc, show (fun a : Tame S × Fin N => r ((e.map f).s a.1 a.2)) = fun a => r.comp f (e.s a.1 a.2) from rfl]

theorem mult_mono (le : 𝔭 ≤ 𝔮) (hV : V' ⊆ V) : D.mult 𝒜 V e 𝔭 k ≤ D.mult 𝒜 V' e 𝔮 k := by
  obtain ⟨Y, T, m⟩ := D.exists_model h𝒜 dp hp sm
  obtain ⟨K, _, f, rfl⟩ := HomotopyMultiplicities.exists_field 𝔭
  obtain ⟨L, _, g, rfl⟩ := HomotopyMultiplicities.exists_field 𝔮
  obtain ⟨r, b⟩ := m.betti
  rw [m.mult_eq, m.mult_eq]
  refine (HomotopyMultiplicities.muAt_le b ⟨0, m.above⟩ (HomotopyMultiplicities.Comm.map (fun _ _ => m.comm _ _) _) _ (by simp) le k).trans ?_
  exact HomotopyMultiplicities.mu_comp (κ := (V \ S.primes : Set _) × ℕ) (HomotopyMultiplicities.finite_homology (b.coeff (ArtinAllFields.OperatorCalculus.tens g)) (by simp) k).1 _ _
    fun a : (V' \ S.primes : Set _) × ℕ => (⟨a.1, hV a.1.2.1, a.1.2.2⟩, a.2)

theorem MultiplicitySumUpperBound.exists_open (h : D.MultiplicitySumUpperBound 𝒜 e 𝔭) (h0 : (p : Λ) ∉ 𝔭) (hV : Ample V) :
    ∃ c ∉ 𝔭, ∀ 𝔯 : Ideal Λ, 𝔯.IsPrime → c ∉ 𝔯 → ∀ s : Finset ℤ, ∑ k ∈ s, D.mult 𝒜 V e 𝔯 k ≤ 2 ^ codim N S := by
  obtain ⟨Y, T, m⟩ := D.exists_model h𝒜 dp hp sm
  obtain ⟨L, _, g, rfl⟩ := HomotopyMultiplicities.exists_field 𝔭
  obtain ⟨r, b⟩ := m.betti
  obtain ⟨s, pf⟩ := m.perf
  choose c ne H using HomotopyMultiplicities.exists_open (T := fun a : (V \ S.primes : Set _) × ℕ => T (a.1, a.2)) b isUnit_one ⟨0, m.above⟩
    (HomotopyMultiplicities.Comm.map (fun _ _ => m.comm _ _) _) (fun a => (e.hecke a.1).coeff a.2) g
  have iff {K : Type} [Field K] (f : Λ →+* K) : p * ∏ k ∈ s.support, c k ∉ RingHom.ker f ↔ f p ≠ 0 ∧ ∀ k ∈ s.support, f (c k) ≠ 0 := by
    rw [RingHom.mem_ker, map_mul, map_prod, ← Ne, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  refine ⟨_, (iff g).2 ⟨h0, fun k _ => ne k⟩, fun 𝔯 _ n t => (Finset.sum_le_sum fun k _ => ?_).trans (h V hV t)⟩
  obtain ⟨K, _, f, rfl⟩ := HomotopyMultiplicities.exists_field 𝔯
  rw [iff] at n
  rw [m.mult_eq, m.mult_eq]
  by_cases z : s k = 0
  · obtain ⟨_, le⟩ := HomotopyMultiplicities.finite_homology (pf.coeff (ArtinAllFields.OperatorCalculus.tens f)) n.1 k
    exact (Submodule.finrank_le _).trans (le.trans (z.trans_le (Nat.zero_le _)))
  · exact H k K f (n.2 k (Finsupp.mem_support_iff.2 z))

theorem MultiplicityLowerBound.mult_eq (r : D.MultiplicityLowerBound e 𝔭) (h : ∀ s : Finset ℤ, ∑ k ∈ s, D.mult 𝒜 V e 𝔭 k ≤ 2 ^ codim N S) :
    D.mult 𝒜 V e 𝔭 k = if k ≤ top N D.K then (codim N S).choose (top N D.K - k).toNat else 0 := by
  let b (k : ℤ) := if k ≤ top N D.K then (codim N S).choose (top N D.K - k).toNat else 0
  have le (k) : b k ≤ D.mult 𝒜 V e 𝔭 k := by
    dsimp only [b]; split_ifs with l
    · refine (r 𝒜 h𝒜 _).trans ?_
      rw [show top N D.K - (top N D.K - k).toNat = k by omega]
      exact D.mult_mono dp hp sm h𝒜 le_rfl V.subset_univ
    · exact Nat.zero_le _
  let s := (Finset.range (codim N S + 1)).image fun j : ℕ => top N D.K - j
  have : ∑ k ∈ s, b k = 2 ^ codim N S := by
    rw [Finset.sum_image fun _ _ _ _ => by simp]; simp [b, Nat.sum_range_choose]
  exact ((Finset.sum_eq_sum_iff_of_le fun k _ => le k).1 ((Finset.sum_le_sum fun k _ => le k).antisymm
    ((h _).trans (this.ge.trans (Finset.sum_le_sum_of_subset (s.subset_insert k))))) k (s.mem_insert_self k)).symm

theorem mult_level {S' : F.Lev} (dp' : S'.IsDeep) {e' : Eig N S' Λ} (sm' : e'.Small) (ex : e'.Extends e.toDatum)
    (δ : ∀ i a, e'.δ i (D.toH S' a) = e.δ i (D.toH S a)) (hk : ∀ v ∉ S'.primes, e'.hecke v = e.hecke v) {c : ℕ} (hc : N * S.primes.card + c = N * S'.primes.card) :
    D.mult 𝒜 V e' 𝔭 k ≤ ∑ j ∈ Finset.range (c + 1), c.choose j * D.mult 𝒜 (V \ S'.primes) e 𝔭 (k + j) := by
  obtain ⟨L, _, f, rfl⟩ := HomotopyMultiplicities.exists_point Λ 𝔭
  obtain ⟨Y, T, m⟩ := D.exists_model h𝒜 dp hp sm
  obtain ⟨Y', T', m'⟩ := D.exists_model h𝒜 dp' hp sm'
  have sub : S.primes ⊆ S'.primes := fun v h => S'.mem_primes.2 (ex.le (S.mem_primes.1 h))
  have card : Nat.card ({v : Tame S' // v.1.1 ∉ S.primes} × Fin N) = c := by
    have : {v : Tame S' // v.1.1 ∉ S.primes} ≃ (S'.primes \ S.primes :) :=
      ⟨fun v => ⟨v.1.1, Finset.mem_sdiff.2 ⟨v.1.1.2, v.2⟩⟩, fun v => have h := Finset.mem_sdiff.1 v.2
        ⟨⟨⟨v, h.1⟩, fun w => h.2 (S.mem_primes.2 (S.isLevel.2 w))⟩, h.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_prod, Nat.card_congr this, Nat.card_eq_finsetCard, Nat.card_fin]
    rw [← Finset.card_sdiff_add_card_eq_card sub] at hc
    linarith
  have ok := sm.ok dp hp
  have ok' := sm'.ok dp' hp
  let ι (a : (V \ S'.primes : Set _) × ℕ) := (a.1.1, a.2)
  rw [m'.mult_eq, ← card]
  refine (((m'.like_st f).comp ι).mu _ k).ge.trans ((D.mu_level h𝒜 ((HomotopyMultiplicities.ae_lim Λ).comp f) ok ok' ⟨ex.le, fun v v' h => ?_, fun v h => ?_⟩
    (HomotopyMultiplicities.ordWild_congr D ok' ok fun i a => congrArg (Units.map _) (δ i a)) ι (fun a => a.1.2.2) _ k).trans
      (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ((((m.like_st f).comp ι).mu _ _).trans_le ?_)))
  · simp only [Datum.map, ex.old v v' h, and_self]
  · exact funext fun i => (congrArg _ (congrFun (ex.new v h) i)).trans (map_zero _)
  obtain ⟨r, b⟩ := m.betti
  rw [m.mult_eq]
  simp only [← fun v : ((V \ S'.primes) \ S.primes : Set _) => hk v v.2.1.2]
  exact HomotopyMultiplicities.mu_comp (κ := (V \ S'.primes : Set _) × ℕ) (HomotopyMultiplicities.finite_homology (b.coeff (ArtinAllFields.OperatorCalculus.tens _)) (by simp) _).1 _ _
    fun a : ((V \ S'.primes) \ S.primes : Set _) × ℕ => (⟨a.1, a.1.2.1⟩, a.2)
end

theorem MultiplicityLowerBound.mono (r : D.MultiplicityLowerBound e 𝔭) (le : 𝔭 ≤ 𝔮) : D.MultiplicityLowerBound e 𝔮 := fun 𝒜 h k => (r 𝒜 h k).trans (D.mult_mono dp hp sm h le le_rfl)

theorem MultiplicitySumUpperBound.anti (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) (h : D.MultiplicitySumUpperBound 𝒜 e 𝔮) (le : 𝔭 ≤ 𝔮) : D.MultiplicitySumUpperBound 𝒜 e 𝔭 :=
  fun V a s => (Finset.sum_le_sum fun _ _ => D.mult_mono dp hp sm h𝒜 le le_rfl).trans (h V a s)

end ArtinAllFields.EF.Sh.Num
