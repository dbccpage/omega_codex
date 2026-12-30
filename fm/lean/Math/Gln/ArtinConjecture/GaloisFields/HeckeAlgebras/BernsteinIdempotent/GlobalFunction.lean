import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinIdempotent.LocalEmbedding
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinLocalGlobalReps
open ArtinGalois.Fam NumberField IsDedekindDomain

variable {B : Base} {D : Datum B}

def Ok (w : RamanujanSelberg.Pl D.K) (g : FiniteAdelicGL₁₁ D) : Prop :=
  (∀ w', ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g = 1) ∧
    ∀ w', w' ≠ w → D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g ∈ Ucg (D := D) w'

lemma localCondition_one (w : RamanujanSelberg.Pl D.K) : Ok w (1 : FiniteAdelicGL₁₁ D) :=
  ⟨fun w' _ => map_one _, fun w' _ _ => by rw [map_one]; exact one_mem_congruenceSubgroup w'⟩

lemma isInLevelAwayFromPlace_mul {w : RamanujanSelberg.Pl D.K} {g g' : FiniteAdelicGL₁₁ D} (h : Ok w g) (h' : Ok w g') : Ok w (g * g') :=
  ⟨fun w' hn => by rw [map_mul, h.1 w' hn, h'.1 w' hn, one_mul],
   fun w' hne hi => by rw [map_mul]; exact congruenceSubgroup_mul_mem (h.2 w' hne hi) (h'.2 w' hne hi)⟩

lemma condition_inv {w : RamanujanSelberg.Pl D.K} {g : FiniteAdelicGL₁₁ D} (h : Ok w g) : Ok w g⁻¹ :=
  ⟨fun w' hn => by rw [map_inv, h.1 w' hn, inv_one],
   fun w' hne hi => by rw [map_inv]; exact congruenceSubgroup_inv_mem (h.2 w' hne hi)⟩

lemma mem_tameLevelSet_iff_ok_and_atW_mem {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (g : FiniteAdelicGL₁₁ D) :
    g ∈ LocalLevelProductSet D ↔ Ok w g ∧ atW D w g ∈ Ucg (D := D) w := by
  constructor
  · intro h
    exact ⟨⟨fun w' hn => (h w').2 hn, fun w' _ hi => (h w').1 hi⟩, (h w).1 hw⟩
  · rintro ⟨hok, hw'⟩ w'
    by_cases hww : w' = w
    · subst hww; exact ⟨fun _ => hw', fun hn => absurd hw hn⟩
    · exact ⟨fun hi => hok.2 w' hww hi, fun hn => hok.1 w' hn⟩

lemma ok_of_mem_tameLevelSet {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) {g : FiniteAdelicGL₁₁ D} (h : g ∈ LocalLevelProductSet D) : Ok w g :=
  ((mem_tameLevelSet_iff_ok_and_atW_mem hw g).1 h).1

lemma one_mem_tameLevelSet : (1 : FiniteAdelicGL₁₁ D) ∈ LocalLevelProductSet D := fun w' =>
  ⟨fun _ => by rw [map_one]; exact one_mem_congruenceSubgroup w', fun _ => map_one _⟩

lemma ok_liftG {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (x : GL (Fin D.N) (w.adicCompletion D.K)) :
    Ok w (localToAdelicGL₂ w x) :=
  ⟨fun w' hn => componentAt_localToAdelicGL_ne (fun h => hn (by rw [h]; exact hw)) x,
   fun w' hne _ => by rw [componentAt_localToAdelicGL_ne hne x]; exact one_mem_congruenceSubgroup w'⟩

lemma ok_inv_mul_iff {w : RamanujanSelberg.Pl D.K} {x y : FiniteAdelicGL₁₁ D} (hx : Ok w x) : Ok w (x⁻¹ * y) ↔ Ok w y := by
  constructor
  · intro h; simpa using isInLevelAwayFromPlace_mul hx h
  · intro h; exact isInLevelAwayFromPlace_mul (condition_inv hx) h

def hfun (w : RamanujanSelberg.Pl D.K) {c : Coef B} (e : GL (Fin D.N) (w.adicCompletion D.K) → c.O) (g : FiniteAdelicGL₁₁ D) : c.O :=
  if Ok w g then e (atW D w g) else 0

lemma globalFunction_ne_zero_imp {w : RamanujanSelberg.Pl D.K} {c : Coef B} {e : GL (Fin D.N) (w.adicCompletion D.K) → c.O} {g : FiniteAdelicGL₁₁ D}
    (h : hfun w e g ≠ 0) : Ok w g ∧ e (atW D w g) ≠ 0 := by
  unfold hfun at h
  split_ifs at h with hg
  · exact ⟨hg, h⟩
  · exact absurd rfl h

lemma heckeFun_eq_local_value {w : RamanujanSelberg.Pl D.K} {c : Coef B} (e : GL (Fin D.N) (w.adicCompletion D.K) → c.O) {g : FiniteAdelicGL₁₁ D}
    (h : Ok w g) : hfun w e g = e (atW D w g) := if_pos h

def IsLocalCosetReps {w : RamanujanSelberg.Pl D.K} {c : Coef B} (e : GL (Fin D.N) (w.adicCompletion D.K) → c.O)
    (R : Finset (GL (Fin D.N) (w.adicCompletion D.K))) : Prop :=
  (∀ x ∈ R, e x ≠ 0) ∧ ∀ y, e y ≠ 0 → ∃! x, x ∈ R ∧ x⁻¹ * y ∈ Ucg (D := D) w

end ArtinGaloisProofs.BernsteinLocalGlobalReps
