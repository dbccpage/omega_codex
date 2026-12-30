import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.TotalComplex
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableChains.Basis
open CategoryTheory Limits Opposite AlgebraicTopology Function
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Moore
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (φ : R →+ S) {X Y : GSp}

def sc (n) : ((stableSimplicialChains R).obj X).obj n →+ ((stableSimplicialChains S).obj X).obj n :=
  .mk' (fun x => (stableChainBasis S X n).repr.symm (Finsupp.mapRange.addMonoidHom φ ((stableChainBasis R X n).repr x))) fun _ _ => by simp only [map_add]

lemma repr_sc (n x c) : (stableChainBasis S X n).repr (sc φ n x) c = φ ((stableChainBasis R X n).repr x c) :=
  DFunLike.congr_fun ((stableChainBasis S X n).repr.apply_symm_apply _) c

lemma sc_mk (n c) (r : R) : sc (X := X) φ n (r • stableChainMk R c) = φ r • stableChainMk S c := by
  classical
  refine (stableChainBasis S X n).ext_elem fun b => ?_
  simp only [repr_sc, ← stableChainBasis_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single_one, Finsupp.single_apply, apply_ite φ, map_zero]

lemma sc_comm {n m} (f : ((stableSimplicialChains R).obj X).obj n ⟶ ((stableSimplicialChains R).obj Y).obj m) (g : ((stableSimplicialChains S).obj X).obj n ⟶ ((stableSimplicialChains S).obj Y).obj m)
    (h : ∀ c (r : R), φ r • g (stableChainMk S c) = sc φ m (r • f (stableChainMk R c))) (x) : g (sc φ n x) = sc φ m (f x) := by
  rw [← (stableChainBasis R X n).linearCombination_repr x, Finsupp.linearCombination_apply]
  simp only [map_finsuppSum, stableChainBasis_apply, sc_mk, map_smul, h]

def tc : Tot R X →+ Tot S X := .mk' (fun x n => sc φ (op (.mk n)) (x n)) fun x y => funext fun n => map_add (sc φ (op (.mk n))) (x n) (y n)

lemma tm_tc_comm (f : X ⟶ Y) (x) : tm f (tc φ x) = tc φ (tm f x) := funext fun n =>
  sc_comm φ (((stableSimplicialChains R).map f).app (op (.mk n))) (((stableSimplicialChains S).map f).app _) (fun c r => by rw [map_app_stableChainMk, map_app_stableChainMk, sc_mk]) (x n)

lemma alternatingFaceMapComplex_d_apply (M : SimplicialObject (ModuleCat.{0} R)) (n : ℕ) (x : M.obj (op (.mk (n + 1)))) :
    ((alternatingFaceMapComplex _).obj M).d (n + 1) n x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • M.δ i x := by
  rw [alternatingFaceMapComplex_obj_d]
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • M.δ i).hom x = _
  simp

lemma td_tc_comm (x : Tot R X) : td (tc φ x) = tc φ (td x) := funext fun n => by
  have key y : ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • ((stableSimplicialChains S).obj X).δ i (sc φ _ y) = sc φ _ (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • ((stableSimplicialChains R).obj X).δ i y) := by
    simp only [map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (sc_comm φ _ _ (fun c r => by
      simp only [SimplicialObject.δ, face_stableChainMk, Finset.smul_sum, map_sum, sc_mk]) y)
  exact (alternatingFaceMapComplex_d_apply ((stableSimplicialChains S).obj X) n _).trans ((key (x _)).trans (congrArg _ (alternatingFaceMapComplex_d_apply ((stableSimplicialChains R).obj X) n _).symm))

def coord : Tot R X ≃ ∀ n : ℕ, BarCell (X.obj (op (.mk n))) n →₀ R := Equiv.piCongrRight fun n => (stableChainBasis R X (op (.mk n))).repr.toEquiv
lemma coord_totalCoeffMap (x : Tot R X) (n c) : coord (tc φ x) n c = φ (coord x n c) := repr_sc φ (op (.mk n)) (x n) c
lemma coord_zero (n c) : coord (0 : Tot R X) n c = 0 := DFunLike.congr_fun (map_zero (stableChainBasis R X (op (.mk n))).repr) c
lemma coord_ext {x y : Tot R X} : x = y ↔ ∀ n c, coord x n c = coord y n c := by simp only [← Finsupp.ext_iff, ← funext_iff, coord.injective.eq_iff]

lemma exists_totalCoeffMap_eq (y : Tot S X) (h : ∀ n c, ∃ r, φ r = coord y n c) : ∃ x, tc φ x = y := by
  choose x hx using fun n => (Finsupp.range_mapRange φ φ.map_zero).ge (show coord y n ∈ _ from h n)
  exact ⟨coord.symm x, coord_ext.2 fun n c => by rw [coord_totalCoeffMap, Equiv.apply_symm_apply, ← hx]; rfl⟩

variable {J : Type} {Z : J → GSp} (π : ∀ j, X ⟶ Z j)

theorem bijective_of_ext (ψ : S →+ T) (hφ : Injective φ) (hψ : Surjective ψ) (e : Exact φ ψ)
    (hR : ∀ i, Bijective fun x j => (H R i).map (π j) x) (hT : ∀ i, Bijective fun x j => (H T i).map (π j) x) :
    ∀ i, Bijective fun x j => (H S i).map (π j) x := by
  have inj X : Injective (tc (X := X) φ) := fun x y => by simp only [coord_ext, coord_totalCoeffMap, hφ.eq_iff, imp_self]
  have surj X : Surjective (tc (X := X) ψ) := fun y => exists_totalCoeffMap_eq ψ y fun _ _ => hψ _
  have ex X (y : Tot S X) (h : tc ψ y = 0) : ∃ x, tc φ x = y := exists_totalCoeffMap_eq φ y fun n c => (e _).1 (by rw [← coord_totalCoeffMap, h, coord_zero])
  rw [bijective_iff_totalChains_lift] at hR hT ⊢
  intro x y hx hy
  obtain ⟨x₁, h1, h2⟩ := hT (tc ψ x) (fun j => tc ψ (y j)) (by simp [td_tc_comm, hx]) (by simp [td_tc_comm, tm_tc_comm, hy])
  obtain ⟨x₁, rfl⟩ := surj _ x₁
  choose y₁ h2 using fun j => (surj _).exists.1 (h2 j)
  obtain ⟨a, ha⟩ := ex _ (x - td x₁) (by simp [← h1, td_tc_comm])
  choose b hb using fun j => ex _ (y j - (tm (π j) x₁ + td (y₁ j))) (by simp [h2, td_tc_comm, tm_tc_comm])
  obtain ⟨x₂, h3, h4⟩ := hR a b (inj _ (by simp [← td_tc_comm, ha, hx])) fun j => inj _ (by simp [← td_tc_comm, ← tm_tc_comm, ha, hb, hy])
  refine ⟨x₁ + tc φ x₂, by simp [td_tc_comm, h3, ha], fun j => ?_⟩
  obtain ⟨y₂, h4⟩ := h4 j
  exact ⟨y₁ j + tc φ y₂, by simp only [← eq_sub_iff_add_eq.1 (hb j), h4, map_add, td_tc_comm, tm_tc_comm]; abel⟩

theorem bijective_pow (p : ℕ) (hp : p ≠ 0) (h : ∀ i, Bijective fun x j => (H (ZMod p) i).map (π j) x) (a : ℕ) :
    ∀ i, Bijective fun x j => (H (ZMod (p ^ a)) i).map (π j) x := by
  induction a with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
    have s (M : ModuleCat.{0} (ZMod (p ^ 0))) := Module.subsingleton (ZMod (p ^ 0)) M
    exact fun i => ⟨fun _ _ _ => (s _).elim _ _, fun _ => ⟨0, funext fun _ => (s _).elim _ _⟩⟩
  | succ a ih =>
    have z (k : ℤ) : ((p ^ a * k : ℤ) : ZMod (p ^ (a + 1))) = 0 ↔ (k : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, pow_succ, mul_dvd_mul_iff_left (by positivity)]
    let φ : ZMod p →+ ZMod (p ^ (a + 1)) := ZMod.lift p ⟨(Int.castAddHom _).comp (.mulLeft ((p : ℤ) ^ a)), (z p).2 (by simp)⟩
    have hφ (k : ℤ) : φ k = ((p ^ a * k : ℤ) : ZMod (p ^ (a + 1))) := ZMod.lift_coe _ _ _
    let ψ : ZMod (p ^ (a + 1)) →+* ZMod (p ^ a) := ZMod.castHom (pow_dvd_pow p a.le_succ) _
    have hψ (k : ℤ) : ψ k = 0 ↔ (p : ℤ) ^ a ∣ k := by rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    refine bijective_of_ext φ π ψ.toAddMonoidHom ((injective_iff_map_eq_zero' _).2 (ZMod.intCast_surjective.forall.2 fun k => by rw [hφ, z]))
      (ZMod.ringHom_surjective ψ) (fun x => ⟨?_, ?_⟩) h ih
    · obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
      intro hx
      obtain ⟨k, rfl⟩ := (hψ x).1 hx
      exact ⟨k, hφ k⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
      rw [hφ]; exact (hψ _).2 ⟨k, rfl⟩

end ArtinAllFields.GammaSpaceModel.Moore
