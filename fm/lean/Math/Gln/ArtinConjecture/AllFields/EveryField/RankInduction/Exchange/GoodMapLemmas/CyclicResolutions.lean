import Gln.ArtinConjecture.AllFields.PatchedComplexes.CommonCurve.Ext
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
namespace ArtinAllFields.EF.RankInduction₂.Ex.GoodMapLemmas
open CategoryTheory ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.CyclicPatchedModules.CommonCurve (IsRes mem_boundaries_bot_iff₃)
open Ideal (span)
variable {B B' : Type} [CommRing B] [CommRing B'] {P P' : CyclicPatchedModules.Cx B} {I I' J K : Ideal B} {i i' j n : ℤ} {t : B} {g : Mat P P'}

theorem form {M : Type} [AddCommGroup M] [Module B M] (u : M →ₗ[B] B) {x : M} (h : x ∈ K • (⊤ : Submodule B M)) : u x ∈ K := by
  simpa using small_map u h

theorem isCh_comm_differential (h : IsChainMapMod ⊥ n g) (i i' j j' : ℤ) (e : i + n = j ∧ i + 1 = i' ∧ j + 1 = j') (p : P.X i) :
    g i' j' (dif P i i' p) = n.negOnePow • dif P' j j' (g i j p) := by
  have := h.entry i i' j j'
  rw [Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at this
  exact LinearMap.congr_fun this p

def IsCocycleModIdeal (J : Ideal B) (u : P.X i →ₗ[B] B) : Prop := ∀ z ∈ boundary₂ P ⊥ i, u z ∈ J

theorem IsCocycleModIdeal.d {u : P.X i' →ₗ[B] B} (h : IsCocycleModIdeal J u) (e : i + 1 = i') (p) : u (dif P i i' p) ∈ J := h _ ((mem_boundaries_bot_iff₃ e).2 ⟨p, rfl⟩)

theorem IsCocycleModIdeal.boundary₂ {u : P.X i →ₗ[B] B} (h : IsCocycleModIdeal J u) (le : J ≤ K) {z} (hz : z ∈ boundary₂ P K i) : u z ∈ K := by
  obtain ⟨y, hy⟩ := (mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel i 1)).1 hz
  simpa using add_mem (form u hy) (le (h.d (sub_add_cancel i 1) y))

theorem IsCocycleModIdeal.step {u : P.X i →ₗ[B] B} (c : IsCocycleModIdeal J u) {h : P.X (i + 1) →ₗ[B] P.X i} (H : ∀ p, t • p - h (dif P i (i + 1) p) ∈ CyclicPatchedModules.boundary₂ P ⊥ i) :
    (∀ p, t * u p - (u ∘ₗ h) (dif P i (i + 1) p) ∈ J) ∧ IsCocycleModIdeal (J ⊔ span {t}) (u ∘ₗ h) := by
  have : ∀ p, t * u p - (u ∘ₗ h) (dif P i (i + 1) p) ∈ J := fun p => by simpa using c _ (H p)
  refine ⟨this, fun z hz => ?_⟩
  obtain ⟨p, rfl⟩ := (mem_boundaries_bot_iff₃ rfl).1 hz
  exact (Submodule.sub_mem_iff_right _ (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ⟨_, rfl⟩))).1 (Ideal.mem_sup_left (this p))

structure IsAug (I : Ideal B) (ε : P.X j →ₗ[B] B) (v : P.X j) : Prop where
  gen : ∀ z, z - ε z • v ∈ boundary₂ P ⊥ j
  ann : ∀ a : B, a • v ∈ boundary₂ P ⊥ j ↔ a ∈ I

section
variable {ε : P.X j →ₗ[B] B} {v : P.X j} (h : IsAug I ε v)
include h
theorem IsAug.bot {z} : z ∈ boundary₂ P ⊥ j ↔ ε z ∈ I := by
  rw [← h.ann, ← Submodule.sub_mem_iff_left _ (h.gen z), sub_sub_cancel]
theorem IsAug.co : IsCocycleModIdeal I ε := fun _ => h.bot.1
theorem IsAug.one : 1 - ε v ∈ I := (h.ann _).1 (by simpa [sub_smul] using h.gen v)
theorem IsAug.mem (le : I ≤ K) {z} : z ∈ boundary₂ P K j ↔ ε z ∈ K :=
  ⟨h.co.boundary₂ le, fun m => (Submodule.sub_mem_iff_left _ (smul_mem_boundaries m v)).1 (bdy_le_bdy_of_le bot_le (h.gen z))⟩
end

variable (R : IsRes P j I)
include R

theorem exists_aug : ∃ (ε : P.X j →ₗ[B] B) (v : _), IsAug I ε v := by
  obtain ⟨v, -, h1, h2⟩ := R.line.gen
  obtain ⟨w, hw⟩ := R.lift ((boundary₂ P ⊥ j).mkQ ∘ₗ LinearMap.toSpanSingleton B _ v) (boundary₂ P ⊥ j).mkQ fun p =>
    (h1 p (R.mem_cyc p)).imp fun a h => ((Submodule.Quotient.eq _).2 h).symm
  exact ⟨w, v, fun p => (Submodule.Quotient.eq _).1 (hw p).symm, h2⟩

theorem hasVal_zero (ht : t ∈ I) : HasVal ⊥ j (0 : P ⟶ P) t := fun p _ => by
  obtain ⟨ε, v, h⟩ := exists_aug R
  simpa [h.bot] using I.mul_mem_right (ε p) ht

theorem exists_hom (ht : t ∈ I) (i : ℤ) : ∃ h : P.X (i + 1) →ₗ[B] P.X i, (∀ p, t • p - h (dif P i (i + 1) p) ∈ boundary₂ P ⊥ i) ∧
    ∃ k : P.X (i + 1 + 1) →ₗ[B] P.X (i + 1), ∀ q, dif P i (i + 1) (h q) = t • q - k (dif P _ _ q) := by
  have H := R.htpy (hasVal_zero R (neg_mem ht))
  rcases lt_or_ge i j with l | l
  · obtain ⟨k, hk⟩ := H (i + 1)
    obtain ⟨h, e⟩ := R.lift (dif P i (i + 1)) (t • LinearMap.id - k ∘ₗ dif P (i + 1) _) fun p => (mem_boundaries_bot_iff₃ rfl).1 (by simpa using hk p)
    exact ⟨h, fun p => R.line.below i l (by simp [cyc, e]), k, e⟩
  · obtain ⟨h, e⟩ := H i
    exact ⟨h, by simpa using e, 0, fun _ => (R.bd _ (by omega)).elim _ _⟩

theorem exists_lift (ht : t ∈ I) {z} (hz : z ∈ cyc P K (i + 1)) : ∃ w ∈ cyc P (span {t} ⊔ K) i,
    ∀ m : P.X (i + 1) →ₗ[B] B, m z * t - m (dif P i (i + 1) w) ∈ K := by
  obtain ⟨h, -, k, e⟩ := exists_hom R ht i
  refine ⟨h z, (mem_cyc_iff rfl).2 ?_, fun m => by simpa [e, mul_comm] using form (m ∘ₗ k) hz⟩
  rw [e]
  exact sub_mem (Submodule.smul_mem_smul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self t)) trivial) (small_mono le_sup_right (small_map k hz))

theorem mem_nulls {l : ℤ} {f : P.X i →ₗ[B] P'.X l} (b : P.X (i + 1) →ₗ[B] P'.X l) (h : ∀ p, f p - b (dif P i (i + 1) p) ∈ boundary₂ P' ⊥ l) :
    f ∈ nulls P P' ⊥ i l := by
  obtain ⟨a, e⟩ := R.lift (dif P' (l - 1) l) (f - b ∘ₗ dif P i (i + 1)) fun p => (mem_boundaries_bot_iff₃ (sub_add_cancel l 1)).1 (h p)
  refine ⟨a, b, ?_⟩
  convert Submodule.zero_mem _
  ext p; simp [e]

theorem null_val {Φ : P ⟶ P} {φ : B} (v : HasVal ⊥ j Φ φ) (i) : (Φ.f i).hom - φ • LinearMap.id ∈ nulls P P ⊥ i i :=
  let ⟨b, h⟩ := R.htpy v i
  mem_nulls R b h

theorem null_of_top (R' : IsRes P' j I') (ch : IsChainMapMod ⊥ n g) {ε : P'.X j →ₗ[B] B} {v} (a : IsAug I' ε v) (e : i + n = j) (w : P.X (i + 1) →ₗ[B] B)
    (h : ∀ p, ε (g i j p) - w (dif P i (i + 1) p) ∈ I') : Null ⊥ n g := by
  suffices ∀ (m : ℕ) (k l : ℤ), k + n = l → l + m = j → ∃ b : P.X (k + 1) →ₗ[B] P'.X l, ∀ p, g k l p - b (dif P k (k + 1) p) ∈ boundary₂ P' ⊥ l by
    intro k l e
    rcases lt_or_ge j l with h | h
    · exact mem_nulls R 0 fun p => by simp [(R'.bd l h).elim (g k l p) 0]
    obtain ⟨b, h⟩ := this (j - l).toNat k l e (by omega)
    exact mem_nulls R b h
  intro m
  induction m with
  | zero =>
    intro k l _ _
    obtain ⟨rfl, rfl⟩ : k = i ∧ l = j := by omega
    exact ⟨w.smulRight v, fun p => by simpa [sub_smul] using add_mem (a.gen (g k l p)) ((a.ann _).2 (h p))⟩
  | succ m ih =>
    intro k l _ _
    obtain ⟨b, h⟩ := ih (k + 1) (l + 1) (by omega) (by omega)
    obtain ⟨a, e⟩ := R.lift (dif P' l (l + 1)) (g (k + 1) (l + 1) - b ∘ₗ dif P _ _) fun p => (mem_boundaries_bot_iff₃ rfl).1 (h p)
    refine ⟨n.negOnePow • a, fun p => R'.line.below l (by omega) ?_⟩
    simp [cyc, e, isCh_comm_differential ch k (k + 1) l (l + 1) (by omega), smul_smul]

open TensorProduct in
theorem isRes_tens {ψ : B →+* B'} (fl : ψ.Flat) : IsRes ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj P) j (I.map ψ) := by
  let _ := ψ.toAlgebra
  have : Module.Flat B B' := fl
  have bd : ∀ i > j, Subsingleton (((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj P).X i) := fun i h =>
    have := R.bd i h
    inferInstanceAs (Subsingleton (B' ⊗[B] P.X i))
  have cy : ∀ (Q : CyclicPatchedModules.Cx B') i y, y ∈ cyc Q ⊥ i ↔ dif Q i (i + 1) y = 0 := by simp [cyc]
  have hb : ∀ i (y : B' ⊗[B] P.X i), y ∈ boundary₂ ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj P) ⊥ i ↔ y ∈ LinearMap.range ((dif P (i - 1) i).baseChange B') :=
    fun i y => mem_boundaries_bot_iff₃ (P := (ArtinAllFields.OperatorCalculus.tens ψ).cx.obj P) (sub_add_cancel i 1)
  obtain ⟨ε, v, a⟩ := exists_aug R
  let N := LinearMap.range ((dif P (j - 1) j).baseChange B')
  have up : ∀ z ∈ boundary₂ P ⊥ j, (1 : B') ⊗ₜ[B] z ∈ N := fun z h => by
    obtain ⟨y, rfl⟩ := (mem_boundaries_bot_iff₃ (sub_add_cancel j 1)).1 h
    exact ⟨1 ⊗ₜ y, rfl⟩
  let E : B' ⊗[B] P.X j →ₗ[B'] B' := (Algebra.linearMap B B' ∘ₗ ε).liftBaseChange B'
  have gen : ∀ y, y - E y • (1 : B') ⊗ₜ[B] v ∈ N := fun y => by
    induction y with
    | zero => simp
    | tmul b z =>
      convert N.smul_mem b (up _ (a.gen z)) using 1
      simp [E, tmul_sub, smul_sub, smul_tmul', Algebra.smul_def]
    | add x y h k => simpa only [map_add, add_smul, add_sub_add_comm] using add_mem h k
  have ann : ∀ b : B', b • (1 : B') ⊗ₜ[B] v ∈ N ↔ b ∈ I.map (algebraMap B B') := fun b => by
    constructor
    · rintro ⟨y, e⟩
      have : E ((dif P (j - 1) j).baseChange B' y) ∈ I.map (algebraMap B B') := by
        clear e
        induction y with
        | zero => simp
        | tmul b z => exact Ideal.mul_mem_left _ b (Ideal.mem_map_of_mem _ (a.co.d (sub_add_cancel j 1) z))
        | add x y h k => simpa only [map_add] using add_mem h k
      simpa [e, E, mul_sub] using add_mem this (Ideal.mul_mem_left _ b (Ideal.mem_map_of_mem (algebraMap B B') a.one))
    · refine fun h => (Ideal.map_le_iff_le_comap (K := N.comap (LinearMap.toSpanSingleton B' _ (1 ⊗ₜ v)))).2 (fun t ht => ?_) h
      simpa using up _ ((a.ann t).2 ht)
  refine ⟨fun i => ?_, bd, ⟨fun i h y _ => (bd i h).elim 0 y ▸ zero_mem _, (1 : B') ⊗ₜ[B] v, (cy _ _ _).2 ((bd _ (by omega)).elim _ _),
    fun y _ => ⟨E y, (hb _ _).2 (gen y)⟩, fun b => (hb _ _).trans (ann b)⟩, fun i h y hy => (hb i y).2 ?_⟩
  · obtain ⟨_, _⟩ := R.ff i
    exact ⟨inferInstanceAs (Module.Finite B' (B' ⊗[B] P.X i)), inferInstanceAs (Module.Free B' (B' ⊗[B] P.X i))⟩
  have ex : Function.Exact (dif P (i - 1) i) (dif P i (i + 1)) := fun z =>
    ⟨fun e => (mem_boundaries_bot_iff₃ (sub_add_cancel i 1)).1 (R.line.below i h (by simpa [cyc])), by rintro ⟨_, rfl⟩; simp⟩
  exact (Module.Flat.lTensor_exact B' ex y).1 ((cy _ _ _).1 hy)

end ArtinAllFields.EF.RankInduction₂.Ex.GoodMapLemmas
