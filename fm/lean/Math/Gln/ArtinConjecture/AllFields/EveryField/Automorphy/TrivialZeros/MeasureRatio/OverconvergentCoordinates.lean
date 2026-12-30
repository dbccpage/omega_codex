import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Coordinates.BaseChange
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundaryValues
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.OverconvergentCoordinates
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa
open ArtinSoluble.L.Rep.Minors (Frames)
open GreenLemma.ThickeningCoordinates (Thick)
variable {Λ B ι : Type} [CommRing Λ] [CommRing B] [Fintype ι] {f : Λ →+* B} {r : B →+* Λ} {e : ι → B}

theorem thick_of [IsNoetherianRing B] (inv : ∀ a, r (f a) = a) (nil : ∀ a, IsNilpotent (a - f (r a))) : Thick f r :=
  ⟨inv, (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).2 fun a (z : r a = 0) => mem_nilradical.2 (by simpa [z] using nil a)⟩

theorem dvd_pow_of {x y : B} {j : ℕ} (z : (y - x) ^ j = 0) : x ∣ y ^ j := by
  have := sub_dvd_pow_sub_pow y (y - x) j
  rwa [sub_sub_cancel, z, sub_zero] at this

theorem thick_dvd (h : Thick f r) (x) : ∃ j : ℕ, x ∣ f (r x ^ j) := Exists.imp (fun j z => by rw [map_pow]; exact dvd_pow_of z) (h.sub x)

theorem coord_eq (F : Frames f 1 e) {a b : ι → Λ} (h : ∑ i, e i * f (a i) = ∑ i, e i * f (b i)) (i) : a i = b i :=
  sub_eq_zero.1 (F.indep (fun i => a i - b i) (by simp [mul_sub, h]) i)

theorem coord_cross (F : Frames f 1 e) {l θ θ' q q' : B} {s s' : Λ} {a a' : ι → Λ} (hs : f s = θ' * q) (ha : θ * q = ∑ i, e i * f (a i)) (hs' : f s' = l * θ' * q')
    (ha' : l * θ * q' = ∑ i, e i * f (a' i)) (i) : a i * s' = s * a' i := by
  refine (coord_eq F (a := (a · * s')) (b := (a' · * s)) ?_ i).trans (mul_comm _ _)
  simp only [map_mul, ← mul_assoc, ← Finset.sum_mul]
  rw [← ha, ← ha', hs, hs']; ring

theorem coord_mem (F : Frames f 1 e) {J : Ideal Λ} {a : ι → Λ} (h : ∑ i, e i * f (a i) ∈ J.map f) (i) : a i ∈ J := by
  have (y) (m : y ∈ Ideal.span (f '' J)) : ∀ w, ∃ b : ι → Λ, b i ∈ J ∧ w * y = ∑ i, e i * f (b i) := by
    induction m using Submodule.span_induction with
    | mem y m =>
      obtain ⟨c, hc, rfl⟩ := m
      intro w
      obtain ⟨b, k⟩ := F.span w
      exact ⟨(b · * c), J.mul_mem_left _ hc, by rw [← one_mul w, k]; simp [Finset.sum_mul, mul_assoc]⟩
    | zero => exact fun _ => ⟨0, by simp⟩
    | add _ _ _ _ u v =>
      intro w
      obtain ⟨⟨b, m, k⟩, b', m', k'⟩ := And.intro (u w) (v w)
      exact ⟨b + b', add_mem m m', by simp [mul_add, k, k', Finset.sum_add_distrib]⟩
    | smul b _ _ u => exact fun w => by simpa [mul_assoc] using u (w * b)
  obtain ⟨b, m, k⟩ := this _ h 1
  rwa [coord_eq F ((one_mul _).symm.trans k) i]

theorem pow_le (h : Thick f r) {I : Ideal B} {J : Ideal Λ} (le : ∀ x ∈ I, r x ∈ J) : ∃ n : ℕ, ∀ k, I ^ (n * k) ≤ (J ^ k).map f := by
  obtain ⟨n, z⟩ := h.nil
  have : I ≤ J.map f ⊔ RingHom.ker r := fun x m => Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem f (le x m), x - f (r x), by simp [h.inv], add_sub_cancel _ _⟩
  refine ⟨1 + n, fun k => ?_⟩
  rw [pow_mul, Ideal.map_pow]
  exact Ideal.pow_right_mono ((Ideal.pow_right_mono this _).trans (Ideal.sup_pow_add_le_pow_sup_pow.trans (by simp [z]))) k

open Bdry in
theorem clear [IsNoetherianRing B] {I : Ideal B} {T : B} {x b : Bdry I T} {n : ℕ} {J : Ideal _} : x - b * Bdry.inv I T ^ n ∈ J ↔ algebraMap B _ T ^ n * x - b ∈ J := by
  rw [← J.unit_mul_mem_iff_mem ((isUnit_T I T).pow n), mul_sub, mul_left_comm, pow_mul_inv_pow, mul_one]

theorem comb_sub (t : Λ) (n : ℕ) (x a : ι → Λ) : f t ^ n * ∑ i, e i * f (x i) - ∑ i, e i * f (a i) = ∑ i, e i * f (t ^ n * x i - a i) := by
  simp [mul_sub, Finset.mul_sum, mul_left_comm]

theorem over_coord [IsNoetherianRing Λ] [IsNoetherianRing B] {I : Ideal Λ} {T : Λ} {I' : Ideal B} {T' : B} [Bdry.Regular I T] [Bdry.Regular I' T'] {φ : Bdry I T →+* Bdry I' T'} {ψ}
    (th : Thick φ ψ) (le : ∀ x ∈ Bdry.ideal I' T', ψ x ∈ Bdry.ideal I T) (hT : φ (algebraMap Λ _ T) = algebraMap B _ T') {e : ι → Bdry I' T'} (F : Frames φ 1 e)
    (sp : ∀ b : B, ∃ a : ι → Λ, algebraMap B _ b = ∑ i, e i * φ (algebraMap Λ _ (a i))) {y : Bdry I' T'} (o : y.IsOver) :
    ∃ x : ι → Bdry I T, y = ∑ i, e i * φ (x i) ∧ ∀ i, (x i).IsOver := by
  obtain ⟨x, hx⟩ := F.span y
  rw [one_mul] at hx
  obtain ⟨c, m, o⟩ := o
  obtain ⟨n, hn⟩ := pow_le th le
  refine ⟨x, hx, fun i => ⟨c * n, c * n + m, Bdry.over_iff.2 fun k => ?_⟩⟩
  obtain ⟨b, hb⟩ := Bdry.over_iff.1 o (n * (k + 1))
  obtain ⟨a, ha⟩ := sp b
  rw [clear, ha, hx, ← hT, comb_sub, show c * (n * (k + 1)) + m = c * n * k + (c * n + m) by ring] at hb
  exact ⟨a i, clear.2 (coord_mem F (hn _ (Ideal.pow_le_pow_right (Nat.le_succ _) hb)) i)⟩

variable [IsCNL Λ] [IsCNL B] {p : ℕ} [Fact p.Prime] [PComplete p Λ] [PComplete p B] [IsLocalHom f] [IsLocalHom r] (h : Thick f r)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] (E : Edge p G) (F : Frames f 1 e)
include h

theorem thick_edge : Thick (E.spec f) (E.spec r) := by
  have : RingHom.id _ = (E.spec r).comp (E.spec f) := Bdry.hom_ext (E.𝕀 Λ) (fun _ m => Ideal.mem_map_of_mem (algebraMap _ (E.𝔸 Λ)) m) fun a => by
    rw [RingHom.comp_apply, (E.extends_spec f).eq, (E.extends_spec r).eq, h.mapCoeff_mapCoeff_eq_self]; rfl
  exact h.map (fun a => RingHom.congr_fun this.symm a) (E.ker_spec r).le

include F

theorem frames_edge : Frames (E.spec f) 1 fun i => algebraMap B _ (e i) :=
  ⟨F.indep_edge E, fun _ => h.span (thick_edge h E).inv (E.ker_spec r).le _ (E.spec_algebraMap f) F _⟩

theorem over_span {y : E.𝔸 B} (o : y.IsOver) : ∃ x : ι → E.𝔸 Λ, y = ∑ i, algebraMap B _ (e i) * E.spec f (x i) ∧ ∀ i, (x i).IsOver := by
  refine over_coord (thick_edge h E) (fun _ m => (E.extends_spec r).mem m) (by rw [(E.extends_spec f).eq, E.mapCoeff_T]) (frames_edge h E F) (fun b => ?_) o
  obtain ⟨a, k⟩ := h.span h.mapCoeff_mapCoeff_eq_self (ker_mapCoeff (G := G) r (IsNoetherian.noetherian _)).le (algebraMap Λ _) (fun _ => mapCoeff_algebraMap ..) F b
  refine ⟨a, ?_⟩
  rw [k, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, (E.extends_spec f).eq, ← IsScalarTower.algebraMap_apply]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.MeasureRatio.OverconvergentCoordinates
