import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.PowerSeriesValues
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectorDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Core
open Filter IsLocalRing
open ArtinSoluble.L.Op (Witt)
open MC (LaurentRing₃)
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra (Witt p) A] {n : ℤ}

theorem coeff_mul (a b : LaurentRing₃ A) (k) : ∀ᶠ s in atTop, LaurentRing₃.coeff k (a * b) = ∑ i ∈ s, LaurentRing₃.coeff i a * LaurentRing₃.coeff (k - i) b := by
  suffices ∀ a b : LaurentSeries A, ∀ᶠ s in atTop, (a * b).coeff k = ∑ i ∈ s, a.coeff i * b.coeff (k - i) from this a b
  intro a b
  obtain ⟨t, m, e⟩ : ∃ t : Finset (ℤ × ℤ), (∀ x, x ∈ t ↔ a.coeff x.1 ≠ 0 ∧ b.coeff x.2 ≠ 0 ∧ x.1 + x.2 = k) ∧ (a * b).coeff k = ∑ x ∈ t, a.coeff x.1 * b.coeff x.2 := by
    refine ⟨_, ?_, HahnSeries.coeff_mul⟩; simp
  refine (eventually_ge_atTop (t.image Prod.fst)).mono fun s le => e.trans (Finset.sum_of_injOn Prod.fst (fun x a y b e => Prod.ext e ?_)
    (fun x a => le (Finset.mem_image_of_mem _ a)) (fun i _ n => ?_) fun x a => by rw [← ((m x).1 a).2.2, add_sub_cancel_left])
  · have := ((m x).1 a).2.2; have := ((m y).1 b).2.2; omega
  · by_contra z
    exact n ⟨(i, k - i), (m _).2 ⟨left_ne_zero_of_mul z, right_ne_zero_of_mul z, by simp⟩, rfl⟩

theorem coeff_alg (s : PowerSeries (Witt p)) (k) : LaurentRing₃.coeff k (algebraMap _ (LaurentRing₃ A) s) = if k < 0 then 0 else algebraMap _ A (s.coeff k.natAbs) :=
  PowerSeries.coeff_coe (s.map (algebraMap _ A)) k

theorem coeff_C (w : Witt p) (a : LaurentRing₃ A) (k) : LaurentRing₃.coeff k (PowerSeries.C w • a) = algebraMap _ A w * LaurentRing₃.coeff k a := by
  suffices ∀ a : LaurentSeries A, (HahnSeries.ofPowerSeries ℤ A ((PowerSeries.C w).map (algebraMap _ A)) * a).coeff k = algebraMap _ A w * a.coeff k from this a
  simp
  exact fun _ => Algebra.smul_def _ _

variable (p A n) in
def low : Submodule (PowerSeries (Witt p)) (LaurentRing₃ A) where
  carrier := {a | ∀ k < n, LaurentRing₃.coeff k a = 0}
  zero_mem' := by simp
  add_mem' a b k l := by rw [map_add, a k l, b k l, add_zero]
  smul_mem' s a h k l := by
    obtain ⟨t, e⟩ := (coeff_mul (algebraMap _ _ s) a k).exists
    refine e.trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [coeff_alg]; split_ifs
    exacts [zero_mul _, mul_eq_zero_of_right _ (h _ (by omega))]

theorem le_low {C : Submodule (PowerSeries (Witt p)) (LaurentRing₃ A)} (h : C.FG) : ∃ n, C ≤ low p A n := by
  obtain ⟨s, rfl⟩ := h
  have (a : LaurentSeries A) : ∀ᶠ n in atBot, ∀ k < n, a.coeff k = 0 := (eventually_le_atBot a.order).mono fun _ l _ k => HahnSeries.coeff_eq_zero_of_lt_order (k.trans_le l)
  exact (s.eventually_all.2 fun a _ => this a).exists.imp fun _ => Submodule.span_le.2

theorem low_fg (sj : Function.Surjective (algebraMap (Witt p) A)) : (low p A n).FG := by
  let t : LaurentRing₃ A := HahnSeries.single n (1 : A)
  convert Submodule.fg_span_singleton (R := PowerSeries (Witt p)) t
  refine le_antisymm (fun a m => Submodule.mem_span_singleton.2 ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 fun k l => HahnSeries.coeff_single_of_ne l.ne)
  choose f e using sj
  refine ⟨.mk fun k => f (LaurentRing₃.coeff (k + n) a), HahnSeries.ext (funext ((add_right_surjective n).forall.2 fun k =>
    HahnSeries.coeff_mul_single_add.trans ((mul_one _).trans ((coeff_alg _ k).trans ?_))))⟩
  split_ifs with l
  · exact (m _ (by omega)).symm
  · rw [PowerSeries.coeff_mk, e, Int.natAbs_of_nonneg (by omega)]; rfl

theorem exists_retraction_low : ∃ pr : LaurentRing₃ A →+ low p A n, ∀ a : low p A n, pr a = a := by
  obtain ⟨f, e⟩ : ∃ f : LaurentRing₃ A → LaurentRing₃ A, ∀ a k, LaurentRing₃.coeff k (f a) = if k < n then LaurentRing₃.coeff k a else 0 := ⟨HahnSeries.truncLT (R := A) n, fun _ _ => rfl⟩
  have ex {a b : LaurentRing₃ A} (h : ∀ k, LaurentRing₃.coeff k a = LaurentRing₃.coeff k b) : a = b := HahnSeries.ext (funext h)
  refine ⟨.mk' (fun a => ⟨a - f a, fun k l => by simp [e, l]⟩) fun a b => Subtype.ext (ex fun k => ?_), fun a => Subtype.ext (ex fun k => ?_)⟩
  · by_cases l : k < n <;> simp [e, l]
  · simpa [e] using a.2 k

theorem exists_pow_smul_low_coeff_eq_zero (nil : IsNilpotent (p : A)) (n k) : ∃ e : ℕ, ∀ a ∈ maximalIdeal (PowerSeries (Witt p)) ^ e • low p A n, LaurentRing₃.coeff k a = 0 := by
  obtain ⟨h, z⟩ := nil
  let I := (low p A (k + 1)).colon (low p A n : Set (LaurentRing₃ A))
  have a : PowerSeries.C (p : Witt p) ∈ I.radical := ⟨h, Submodule.mem_colon.2 fun a _ k _ => by rw [← map_pow, coeff_C]; simp [z]⟩
  have b : PowerSeries.X ∈ I.radical := ⟨(k + 1 - n).toNat, Submodule.mem_colon.2 fun a m j l => by
    obtain ⟨t, e⟩ := (coeff_mul (algebraMap (PowerSeries (Witt p)) _ (.X ^ (k + 1 - n).toNat)) a j).exists
    refine e.trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [coeff_alg, PowerSeries.coeff_X_pow]; split_ifs
    exacts [zero_mul _, mul_eq_zero_of_right _ (m _ (by omega)), by simp]⟩
  obtain ⟨e, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal _) (J := I) (fun s m => by
    obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (EF.Op.WittRing.max_eq.le (mt PowerSeries.isUnit_iff_constantCoeff.2 m))
    rw [s.eq_X_mul_shift_add_const, e, map_mul]
    exact add_mem (Ideal.mul_mem_right _ _ b) (Ideal.mul_mem_right _ _ a)) (IsNoetherian.noetherian _)
  exact ⟨e, fun a m => Submodule.smul_le.2 (fun s m => Submodule.mem_colon.1 (le m)) m k (by omega)⟩

theorem fcts (nil : IsNilpotent (p : A)) {R : Type} [CommRing R] (r : A →+* R) (k) : EF.Op.TestVectors₂.ContinuousOnFG (PowerSeries (Witt p)) (r.toAddMonoidHom.comp (LaurentRing₃.coeff k)) := fun _ fg =>
  let ⟨n, le⟩ := le_low fg; (exists_pow_smul_low_coeff_eq_zero (p := p) nil n k).imp fun _ h a m => (congrArg r (h a (Submodule.smul_mono le_rfl le m))).trans r.map_zero

end ArtinAllFields.EF.An.Core
