import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.NewtonIdentities
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension}
open scoped Classical

section
variable {k : Type} [Field k] {P Q : Polynomial k} {s t : ℕ → k}

def HasLog (P : Polynomial k) (s : ℕ → k) : Prop :=
  P.coeff 0 = 1 ∧ ((derivative P : Polynomial k) : PowerSeries k) = -(PowerSeries.mk (fun i => s (i + 1)) * P)

theorem hasLog_iff : HasLog P s ↔ P.coeff 0 = 1 ∧
    ∀ n, P.coeff (n + 1) * (n + 1) = -∑ i ∈ Finset.range (n + 1), P.coeff (n - i) * s (i + 1) := by
  simp only [HasLog, PowerSeries.ext_iff, coeff_coe, coeff_derivative, map_neg, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_comm (s _)]

theorem HasLog.unique [CharZero k] (a : HasLog P s) (b : HasLog Q s) : P = Q := by
  rw [hasLog_iff] at a b
  ext n
  induction n using Nat.case_strong_induction_on with
  | hz => rw [a.1, b.1]
  | hi n ih => exact mul_right_cancel₀ n.cast_add_one_ne_zero (by simp only [a.2, b.2, ih _ (Nat.sub_le ..)])

theorem HasLog.prod {ι : Type} {S : Finset ι} {P : ι → Polynomial k} {s : ι → ℕ → k} (h : ∀ i ∈ S, HasLog (P i) (s i)) :
    HasLog (∏ i ∈ S, P i) fun n => ∑ i ∈ S, s i n := by
  induction S using Finset.cons_induction with
  | empty => simp [hasLog_iff, coeff_one]
  | cons a S _ ih =>
    obtain ⟨a, b⟩ := (Finset.forall_mem_cons ..).1 h
    simp only [Finset.prod_cons, Finset.sum_cons]
    refine ⟨by rw [mul_coeff_zero, a.1, (ih b).1, one_mul], ?_⟩
    rw [derivative_mul, coe_add, coe_mul, coe_mul, coe_mul, a.2, (ih b).2,
      show ∀ u v : ℕ → k, (PowerSeries.mk fun i => u i + v i) = .mk u + .mk v from fun _ _ => by ext; simp]
    ring

theorem hasLog_cyc (c : k) {f : ℕ} (f0 : f ≠ 0) : HasLog (1 - C c * .X ^ f) fun n => f * if f ∣ n then c ^ (n / f) else 0 := by
  refine ⟨by simp [f0.symm], PowerSeries.ext fun n => ?_⟩
  rw [coeff_coe, coeff_derivative]
  push_cast
  rw [mul_sub, ← mul_assoc, mul_one, map_neg, map_sub, PowerSeries.coeff_mul_X_pow']
  obtain h | rfl | h := lt_trichotomy (n + 1) f
  · simp [coeff_one, h.ne, Nat.not_dvd_of_pos_of_lt n.succ_pos h, show ¬ f ≤ n by omega]
  · simp [coeff_one, mul_comm _ c]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt_succ h)
    simp [coeff_one, add_right_comm m f, Nat.add_div_right _ (Nat.pos_of_ne_zero f0), pow_succ, mul_assoc]
end

theorem frob_mem {k : DworkFamily.St.Fld} [NumberField k] {v : QPlace} {φ} (hφ : v.IsFrob φ) (hI : v.I ≤ k.fixingSubgroup) (j : ℕ) :
    φ ^ j ∈ k.fixingSubgroup ↔ Z.resDeg k.fixingSubgroup v ∣ j := by
  rw [← (resDeg_spec hφ).2, sup_of_le_left (le_inf v.I_le_D hI)]
  exact (and_iff_right (pow_mem hφ.mem_D j)).symm

theorem eventually_unr {U : Set GQ} (h : U ∈ nhds 1) : ∀ᶠ v in Z.almostAll, ∀ i ∈ v.I, i ∈ U := by
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 h)
  obtain ⟨n, hn⟩ := QPlace.exists_ram_bound (U := W.toSubgroup) W.isOpen
  exact ((eventually_gt_atTop n).comap QPlace.char).mono fun v k i hi => interior_subset (hW (hn v (by omega) hi))

theorem ind_frob {π α : Z.Form} {ψ} (le : α.G ≤ π.G) (av : α.IsPadicAvatar Bz.ι ψ) {t : Fin B.p → GQ} (mem : ∀ a, t a ∈ π.G)
    (inj : ∀ a b, (t a)⁻¹ * t b ∈ α.G → a = b) (sur : ∀ g ∈ π.G, ∃ a, (t a)⁻¹ * g ∈ α.G)
    (h : ∀ᶠ v in Z.almostAll, ∀ φ, v.IsFrob φ → HasLog (π.H Bz.ι v) fun n => ∑ a, Set.indicator α.G ψ ((t a)⁻¹ * (φ ^ Z.resDeg π.G v) ^ n * t a)) :
    ∀ᶠ v in Z.almostAll, ∃ s : Finset QPlace, Set.BijOn α.pl s (α.pl '' {w | π.pl w = π.pl v}) ∧
      π.euler (π.pl v) = ∏ w ∈ s, (α.euler (α.pl w)).comp (.X ^ (Z.resDeg α.G w / Z.resDeg π.G w)) := by
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one α.isOpen α.G.one_mem
  have mv : ∀ a, Tendsto ((t a)⁻¹ • ·) Z.almostAll Z.almostAll := fun a => tendsto_comap_iff.2 (tendsto_comap.congr fun v => (v.char_smul _).symm)
  have un := eventually_unr W.mem_nhds_one
  have same : ∀ (π : Z.Form) {v w}, π.pl v = π.pl w → ∃ g ∈ π.G, g • v = w := fun π _ _ => (C.Zeta.place_eq_iff_exists_smul (F := π.K)).1
  filter_upwards [h, un, eventually_all.2 fun a => (mv a).eventually (un.and av.frob)] with v h hI loc
  obtain ⟨φ₀, hφ⟩ := v.exists_isFrob
  obtain ⟨s, sub, si, im⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := α.pl) (Set.range fun a => (t a)⁻¹ • v)
    (Finset.univ.image fun a => α.pl ((t a)⁻¹ • v)) fun _ k => (Finset.mem_image.1 k).elim fun a k => ⟨_, ⟨a, rfl⟩, k.2⟩
  refine ⟨s, ⟨fun w k => ⟨w, (sub k).elim fun a e => e ▸ π.place_smul₄ (inv_mem (mem a)) v, rfl⟩, si, ?_⟩, ?_⟩
  · rintro _ ⟨w, e, rfl⟩
    obtain ⟨g, hg, rfl⟩ := same π e
    obtain ⟨a, ha⟩ := sur g hg
    rw [← Finset.coe_image, im]
    exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, by rw [smul_smul, α.place_smul₄ ha]⟩
  refine Polynomial.map_injective _ Bz.ι.injective ((h φ₀ hφ).unique ?_)
  have split : ∀ F : Fin B.p → ℂ_[B.p], ∑ a, F a = ∑ w ∈ s, ∑ a with α.pl ((t a)⁻¹ • v) = α.pl w, F a := fun F => by
    rw [← Finset.sum_fiberwise_of_maps_to fun _ => Finset.mem_image_of_mem fun a => α.pl ((t a)⁻¹ • v), ← im, Finset.sum_image si]
  simp only [split, Polynomial.map_prod]
  refine .prod fun w k => ?_
  obtain ⟨b, rfl⟩ := sub k
  obtain ⟨hI', fr⟩ := loc b
  have hx := mem b
  beta_reduce
  generalize t b = x at hI' fr hx
  have rK : Z.resDeg π.G (x⁻¹ • v) = Z.resDeg π.G v :=
    Z.resDeg_conj (fun g => by rw [inv_inv, mul_mem_cancel_right hx, mul_mem_cancel_left (inv_mem hx)]) v
  obtain ⟨f, hf⟩ := Z.resDeg_dvd le (x⁻¹ • v)
  have r0 := Nat.pos_of_ne_zero (π.resDeg_ne_zero v)
  have f0 : f ≠ 0 := right_ne_zero_of_mul (hf ▸ α.resDeg_ne_zero _)
  rw [rK] at hf
  have mK : ∀ j : ℕ, φ₀ ^ j ∈ π.G ↔ Z.resDeg π.G v ∣ j := frob_mem (k := π.K) hφ fun i k => le (hW (hI i k))
  have mU : ∀ j : ℕ, (x⁻¹ * φ₀ * x⁻¹⁻¹) ^ j ∈ α.G ↔ Z.resDeg α.G (x⁻¹ • v) ∣ j := frob_mem (k := α.K) (hφ.smul x⁻¹) fun i k => hW (hI' i k)
  obtain ⟨φ, eφ⟩ : ∃ φ, φ₀ ^ Z.resDeg π.G v = φ := ⟨_, rfl⟩
  have φK : φ ∈ π.G := eφ ▸ (mK _).2 dvd_rfl
  have cp : ∀ n, (x⁻¹ * φ₀ * x⁻¹⁻¹) ^ (Z.resDeg π.G v * n) = x⁻¹ * φ ^ n * x := fun n => by rw [conj_pow, pow_mul, eφ, inv_inv]
  have mU : ∀ n : ℕ, x⁻¹ * φ ^ n * x ∈ α.G ↔ f ∣ n := fun n => by rw [← cp, mU, hf, Nat.mul_dvd_mul_iff_left r0]
  rw [eφ, rK, hf, Nat.mul_div_cancel_left _ r0, Polynomial.map_comp, ← Z.Form.H,
    fr _ ⟨(mU f).2 dvd_rfl, _, hφ.smul x⁻¹, by rw [hf, cp, inv_mul_cancel]; exact one_mem _⟩]
  simp only [Polynomial.map_pow, map_X, sub_comp, one_comp, mul_comp, C_comp, X_comp]
  refine (congrArg (HasLog _) (funext fun n => ?_)).mp (hasLog_cyc _ f0)
  have val : (if f ∣ n then ψ (x⁻¹ * φ ^ f * x) ^ (n / f) else 0) = Set.indicator α.G ψ (x⁻¹ * φ ^ n * x) := by
    refine (if_ctx_congr (mU n) ?_ fun _ => rfl).symm
    rintro ⟨m, rfl⟩
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero f0)]
    induction m with
    | zero => simpa using av.char.one
    | succ m ih => rw [pow_succ, ← ih, ← av.char.mul _ ((mU _).2 ⟨m, rfl⟩) _ ((mU _).2 dvd_rfl)]; exact congrArg ψ (by group)
  choose a ha using fun i : ℕ => sur _ (mul_mem (pow_mem φK i) hx)
  rw [val, ← nsmul_eq_mul, ← Fin.sum_const]
  refine Finset.sum_nbij (fun i => a i.1) (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    (Function.Injective.injOn (.of_lt_imp_ne fun i j l e => ?_)) (fun z hz => ?_) fun i _ => ?_
  · rw [← α.place_smul₄ (ha i) (x⁻¹ • v), mul_smul, mul_smul, smul_inv_smul, QPlace.mem_D.1 (pow_mem (eφ ▸ pow_mem hφ.mem_D _ : φ ∈ v.D) i)]
  · have := mul_mem (inv_mem (ha i)) (ha j)
    rw [show a i = a j from e, ← pow_mul_pow_sub φ (show i.1 ≤ j.1 from l.le)] at this
    have := Nat.le_of_dvd (by omega) ((mU (j - i)).1 (by simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using this)); omega
  · obtain ⟨u, hu, e⟩ := same α (Finset.mem_filter.1 hz).2.symm
    obtain ⟨j, i, hi, e⟩ := hφ.generates (U := W.toSubgroup) W.isOpen (g := t z * u * x⁻¹) (by rw [QPlace.mem_D, mul_smul, mul_smul, e, smul_inv_smul])
    have hw := (QuotientGroup.eq (b := φ₀ ^ j * i)).1 e
    rw [← mul_assoc, W.toSubgroup.mul_mem_cancel_right (hI i hi)] at hw
    obtain ⟨j, rfl⟩ := (mK j).1 ((mul_mem_cancel_left (inv_mem (mul_mem (mul_mem (mem z) (le hu)) (inv_mem hx)))).1 (le (hW hw)))
    rw [pow_mul, eφ, ← Nat.mod_add_div j f, pow_add] at hw
    refine ⟨⟨j % f, j.mod_lt (by omega)⟩, Finset.mem_coe.2 (Finset.mem_univ _), inj _ _ ?_⟩
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, mul_one] using
      α.G.mul_mem (mul_mem (ha (j % f)) ((mU _).2 ⟨j / f, rfl⟩)) (inv_mem (α.G.mul_mem hu (hW (W.isNormal'.conj_mem _ hw x⁻¹))))
  · have hu := ha i
    rw [show (t (a i))⁻¹ * φ ^ n * t (a i) = (t (a i))⁻¹ * (φ ^ i.1 * x) * (x⁻¹ * φ ^ n * x) * ((t (a i))⁻¹ * (φ ^ i.1 * x))⁻¹ by group]
    generalize (t (a i))⁻¹ * (φ ^ i.1 * x) = u at hu
    refine (if_ctx_congr ((mul_mem_cancel_right (inv_mem hu)).trans (mul_mem_cancel_left hu)) (fun m => ?_) fun _ => rfl).symm
    rw [av.char.mul _ (mul_mem hu m) _ (inv_mem hu), av.char.mul _ hu _ m, mul_right_comm, ← av.char.mul _ hu _ (inv_mem hu),
      mul_inv_cancel, av.char.one, one_mul]

end ArtinSoluble.Main.LayerFamilies
