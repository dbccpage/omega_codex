import Gln.ArtinConjecture.GaloisFields.Assembly.CyclicBaseChange.PointSequence
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SatakeParameters.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence

section one
variable {F : Type} [Field F] [NumberField F]

def AgreeAtPositivePowers (a a' : Dat F) : Prop := ∀ v m, 0 < m → a v m = a' v m

theorem agreeAtPositivePowers_refl (a : Dat F) : AgreeAtPositivePowers a a := fun _ _ _ => rfl

theorem term_eq_of_agreeAtPositivePowers {a a' b b' : Dat F} (h : AgreeAtPositivePowers a a') (h' : AgreeAtPositivePowers b b') (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) :
    term a b z p = term a' b' z p := by
  unfold term; rw [h p.1 (p.2 + 1) (Nat.succ_pos _), h' p.1 (p.2 + 1) (Nat.succ_pos _)]

theorem zeta_eq_of_agreeAtPositivePowers {a a' b b' : Dat F} (h : AgreeAtPositivePowers a a') (h' : AgreeAtPositivePowers b b') (z : ℂ) : Z a b z = Z a' b' z := by
  unfold Z; congr 1; funext p; exact term_eq_of_agreeAtPositivePowers h h' z p

theorem ip_congr_of_eqP {a a' b b' : Dat F} (h : AgreeAtPositivePowers a a') (h' : AgreeAtPositivePowers b b') : ip a b = ip a' b' :=
  datumInner_congr fun x _ => zeta_eq_of_agreeAtPositivePowers h h' x

theorem conv_of_agreeAtPositivePowers {a a' : Dat F} (h : AgreeAtPositivePowers a a') (ha : Conv a) : Conv a' := by
  intro x hx; refine (ha x hx).congr fun p => ?_
  rw [term_eq_of_agreeAtPositivePowers h h]

theorem finiteNorm_of_agreeAtPositivePowers {a a' : Dat F} (h : AgreeAtPositivePowers a a') (ha : HasFiniteNorm a) : HasFiniteNorm a' := by
  obtain ⟨hc, C, hC⟩ := ha
  exact ⟨conv_of_agreeAtPositivePowers h hc, C, fun x hx hx' => by rw [← zeta_eq_of_agreeAtPositivePowers h h]; exact hC x hx hx'⟩

theorem pair_of_agreeAtPositivePowers {a a' b b' : Dat F} {c : ℂ} (h : AgreeAtPositivePowers a a') (h' : AgreeAtPositivePowers b b') (hp : Pair a b c) : Pair a' b' c :=
  ⟨conv_of_agreeAtPositivePowers h hp.1, conv_of_agreeAtPositivePowers h' hp.2.1, hp.2.2.congr fun x => by rw [zeta_eq_of_agreeAtPositivePowers h h']⟩

theorem term_mul (η a b : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) : term (η * a) b z p = term a (star η * b) z p := by
  unfold term
  simp only [Pi.mul_apply, Pi.star_apply, star_mul', star_star]
  ring

theorem inner_mul_left_eq_inner_star_mul (η a b : Dat F) : ip (η * a) b = ip a (star η * b) :=
  datumInner_congr fun x _ => by unfold Z; congr 1; funext p; exact term_mul η a b x p

theorem ip_mul_right_eq_ip_star_mul (η a b : Dat F) : ip a (η * b) = ip (star η * a) b := by
  rw [inner_mul_left_eq_inner_star_mul, star_star]

def Bdd (C : ℝ) (a : Dat F) : Prop := ∀ v m, ‖a v m‖ ≤ C

theorem Bdd.mul {C C' : ℝ} {a b : Dat F} (ha : Bdd C a) (hb : Bdd C' b) (hC : 0 ≤ C) : Bdd (C * C') (a * b) :=
  fun v m => by
    simp only [Pi.mul_apply, norm_mul]; exact mul_le_mul (ha v m) (hb v m) (norm_nonneg _) hC

theorem Bdd.star {C : ℝ} {a : Dat F} (ha : Bdd C a) : Bdd C (star a) := fun v m => by
  simp only [Pi.star_apply, norm_star]; exact ha v m

theorem Bdd.add {C C' : ℝ} {a b : Dat F} (ha : Bdd C a) (hb : Bdd C' b) : Bdd (C + C') (a + b) := fun v m => by
  simp only [Pi.add_apply]; exact (norm_add_le _ _).trans (add_le_add (ha v m) (hb v m))

theorem Bdd.sub {C C' : ℝ} {a b : Dat F} (ha : Bdd C a) (hb : Bdd C' b) : Bdd (C + C') (a - b) := fun v m => by
  simp only [Pi.sub_apply]; exact (norm_sub_le _ _).trans (add_le_add (ha v m) (hb v m))

theorem Bdd.mono {C C' : ℝ} {a : Dat F} (ha : Bdd C a) (h : C ≤ C') : Bdd C' a := fun v m => (ha v m).trans h

theorem bd_mul_bdd {ϑ C : ℝ} {a η : Dat F} (hC : 0 ≤ C) (hη : Bdd C η) (ha : Bd ϑ a) : Bd ϑ (η * a) := by
  obtain ⟨D, _, hD⟩ := bd_pos ha
  refine ⟨C * D, fun v m hm => ?_⟩
  simp only [Pi.mul_apply, norm_mul]
  rw [mul_assoc]; exact mul_le_mul (hη v m) (hD v m hm) (norm_nonneg _) hC

theorem bd_of_bdd {ϑ C : ℝ} {a : Dat F} (hC : 0 ≤ C) (hϑ : ϑ ≤ 1 / 2) (ha : Bdd C a) : Bd ϑ a := by
  refine ⟨C, fun v m _ => (ha v m).trans ?_⟩
  have h1 : (1 : ℝ) ≤ RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m) :=
    Real.one_le_rpow (one_lt_residueCard₁₈ v).le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  nlinarith

theorem bd_add {ϑ : ℝ} {a b : Dat F} (ha : Bd ϑ a) (hb : Bd ϑ b) : Bd ϑ (a + b) := by
  obtain ⟨C, _, hC⟩ := bd_pos ha
  obtain ⟨D, _, hD⟩ := bd_pos hb
  refine ⟨C + D, fun v m hm => ?_⟩
  simp only [Pi.add_apply]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]; exact add_le_add (hC v m hm) (hD v m hm)

theorem bd_smul {ϑ : ℝ} {a : Dat F} (c : ℂ) (ha : Bd ϑ a) : Bd ϑ (c • a) := by
  obtain ⟨C, _, hC⟩ := bd_pos ha
  refine ⟨‖c‖ * C, fun v m hm => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC v m hm) (norm_nonneg _)

theorem bd_sub {ϑ : ℝ} {a b : Dat F} (ha : Bd ϑ a) (hb : Bd ϑ b) : Bd ϑ (a - b) := by
  have := bd_add ha (bd_smul (-1) hb); convert this using 1; funext v m; simp [sub_eq_add_neg]

theorem bd_zero (ϑ : ℝ) : Bd ϑ (0 : Dat F) := ⟨0, fun v m _ => by simp⟩

theorem bd_mono {ϑ ϑ' : ℝ} {a : Dat F} (h : ϑ' ≤ ϑ) (ha : Bd ϑ a) : Bd ϑ' a := ArtinGaloisProofs.StrongMultiplicityOnePairs.bd_mono h ha

theorem ae_refl (a : Dat F) : EqAtAlmostAllPlaces a a := Eventually.of_forall fun _ _ _ => rfl

theorem ae_symm {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a := h.mono fun _ hv m hm => (hv m hm).symm

theorem ae_trans {a b c : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c :=
  (h.and h').mono fun _ hv m hm => (hv.1 m hm).trans (hv.2 m hm)

theorem ae_of_agreeAtPositivePowers {a b : Dat F} (h : AgreeAtPositivePowers a b) : EqAtAlmostAllPlaces a b := Eventually.of_forall fun v m hm => h v m hm

theorem ae_add {a b c d : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces c d) : EqAtAlmostAllPlaces (a + c) (b + d) :=
  (h.and h').mono fun _ hv m hm => by simp only [Pi.add_apply, hv.1 m hm, hv.2 m hm]

theorem ae_sub {a b c d : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces c d) : EqAtAlmostAllPlaces (a - c) (b - d) :=
  (h.and h').mono fun _ hv m hm => by simp only [Pi.sub_apply, hv.1 m hm, hv.2 m hm]

theorem ae_mul {a b c d : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces c d) : EqAtAlmostAllPlaces (a * c) (b * d) :=
  (h.and h').mono fun _ hv m hm => by simp only [Pi.mul_apply, hv.1 m hm, hv.2 m hm]

theorem ae_star {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (star a) (star b) :=
  h.mono fun _ hv m hm => by simp only [Pi.star_apply, hv m hm]

theorem ae_smul {a b : Dat F} (c : ℂ) (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (c • a) (c • b) :=
  h.mono fun _ hv m hm => by simp only [Pi.smul_apply, hv m hm]

def dL (l : List (RamanujanSelberg.Form F)) : Dat F := (l.map cuspFormDatum).sum

theorem listDatum_nil : dL ([] : List (RamanujanSelberg.Form F)) = 0 := rfl
theorem listDatum_cons (f : RamanujanSelberg.Form F) (l : List (RamanujanSelberg.Form F)) : dL (f :: l) = cuspFormDatum f + dL l := by simp [dL]
theorem dL_append_eq_add (l l' : List (RamanujanSelberg.Form F)) : dL (l ++ l') = dL l + dL l' := by simp [dL]

theorem listDatum_apply (l : List (RamanujanSelberg.Form F)) (v : RamanujanSelberg.Pl F) (m : ℕ) : dL l v m = (l.map fun f => cuspFormDatum f v m).sum := by
  induction l with
  | nil => rfl
  | cons f l ih => rw [listDatum_cons, Pi.add_apply, Pi.add_apply, ih]; simp

def ofList (l : List (RamanujanSelberg.Form F)) : RamanujanSelberg.RealIsobaricSum F := ⟨l.length, fun i => l.get i, fun _ => 0⟩

theorem sum_get {M : Type} [AddCommMonoid M] (l : List (RamanujanSelberg.Form F)) (g : RamanujanSelberg.Form F → M) :
    ∑ i : Fin l.length, g (l.get i) = (l.map g).sum := by
  rw [← List.sum_ofFn]; congr 1
  conv_rhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]; rfl

theorem sumDatum_ofList (l : List (RamanujanSelberg.Form F)) : isobaricSumDatum (ofList l) = dL l := by
  funext v m
  rw [listDatum_apply, ← sum_get]
  simp [isobaricSumDatum, ofList]
  rfl

theorem ofList_unitary (l : List (RamanujanSelberg.Form F)) : (ofList l).Unitary := fun _ => rfl

theorem isSum_ofList {l : List (RamanujanSelberg.Form F)} (h : ∀ f ∈ l, ArtinGalois.Aut.Sph f.φ) : IsSum (ofList l) :=
  ⟨ofList_unitary l, fun i => h _ (List.get_mem l i)⟩

end one
end ArtinGaloisProofs.e_core
