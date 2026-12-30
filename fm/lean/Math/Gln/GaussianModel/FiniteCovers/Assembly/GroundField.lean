import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Motives.BaseOverCover

namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction Filter Topology Set GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Places MeasureTheory TopologicalSpace
open LanglandsGroupTheory.Motivic (exists_tower exists_extension)

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Saturated L] {Θ : Integers.Theta L} {D : PrimeDivisors L Nat.Primes}

theorem exists_spread_ground [HasReadings L] (s : Spread Θ D) {M₀ : Cover Θ (.prod GalQ)} (t : TrueFrobenius M₀) : ∃ Θ' F, ∃ same : SameField Θ Θ',
    Spread Θ' Θ'.primes ∧ SlidingFunctions.Ground Θ' F ∧ ∀ {Z : Flow} (K : Cover Θ Z) {q}, Restricts K M₀ q →
      ∃ E : SlidingFunctions.Extension Θ' F Z, E.toCover = same.cover K ∧ E.galois = (Flow.snd GalQ).comp q.hom := by
  choose L' _ _ _ R using fun Z (N : Cover Θ Z) => CoversAreCurves.out N
  replace R Z N := (R Z N).some
  have curves {Z : Flow} (N : Cover Θ Z) (lie : Z.Lie) : ∃ C : FullCurve D Z, Inside N.act (.ofHom (.id Z)) C ∧
      (∀ p, ∀ᵐ v ∂placesOver D p, C.frob (p, v) ∈ N.act.periods v) ∧ C.energy = (R Z N).curve.energy ∧
      ∀ p, (∀ᵐ v ∂placesOver D p, ∀ u ∈ N.act.periods v, Z.pos u = 0 → u = 1) → p ∈ C.good := by
    obtain ⟨θ⟩ := s.nonempty_choice N
    obtain ⟨C, i, e, -, energy, good⟩ := s.exists_curve (R Z N) θ (.ofHom (.id Z)) lie
    exact ⟨C, i, by rw [e]; exact θ.period, funext energy, fun p h => (good p).2 (ae_stab _ 0 isClosed_singleton h)⟩
  have pull {Z Z' : Flow} {M : Cover Θ Z} {N : Cover Θ Z'} {q ψ} {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R' : Realisation M L') (lie : Z'.Lie)
      (r : Restricts M N q) (o : Rules.IsOpenProfile ψ) : R'.curve.energy (ψ ∘ q) = (R Z' N).curve.energy ψ :=
    let ⟨_, i, h, _⟩ := curves N lie; s.energy_eq R' r (i.periods_eq h) _ o
  obtain ⟨C, i, -⟩ := curves Θ.cover Flow.line.lie
  obtain ⟨F, tower⟩ := exists_tower s t
  have same := i.sameField
  have towers {Z : Flow} (M : Cover (bandTheta C) Z) (le : M₀.field ≤ M.field) : ∃ T : Tower F M.act, ∀ {Z' : Flow} {N : Cover (bandTheta C) Z'} {q} (h),
      Restricts M N q → (T.curve q h).BelongsTo N ∧ ∀ ψ, Rules.IsOpenProfile ψ → (T.curve q h).energy ψ = (R Z' (same.symm.cover N)).curve.energy ψ := by
    obtain ⟨T, -, ⟨_, _, _, _, R', e⟩, per⟩ := tower _ (exists_restricts (same.symm.cover M) M₀ le).choose_spec
    refine ⟨T, fun {Y N q} lie r => ⟨?_, fun ψ o => (T.energy_curve q lie o).trans (e ▸ pull R' lie ⟨r.1, r.2⟩ o)⟩⟩
    have mem w ψ : N.field ((T.curve q lie).K w ψ) := r.mem.2 ⟨T.mem_K q lie w ψ, per.2 q lie w ψ⟩
    exact belongsTo ⟨mem, q.surjective.forall.2 fun u _ _ o m => (r.act (mem ..) u).trans (T.act_K q lie u o m)⟩
      fun p => (per.1 p).mono fun v h => T.frob_curve q lie _ ▸ r.period h
  have composita (Z : ℕ → Flow) (N : ∀ i, Cover (bandTheta C) (Z i)) : ∃ (Z' : Flow) (M : Cover (bandTheta C) Z'), HasTower F M ∧ ∀ i, (N i).field ≤ M.field := by
    obtain ⟨Z', M, le⟩ := GaloisCurveConstruction.exists_compositum (Z := fun i : Option ℕ => i.elim (.prod GalQ) Z) (Option.rec (same.cover M₀) N)
    obtain ⟨T, h⟩ := towers M (le none)
    exact ⟨Z', M, ⟨T, fun Y q lie => (exists_quotient M q).imp fun N r => ⟨(h lie r).1, fun _ _ _ => ⟨r.mem, r.act⟩⟩⟩, fun i => le (some i)⟩
  obtain ⟨T₀, gal, -, per₀, -⟩ := tower M₀ (q := .ofHom (.id _)) ⟨by simp +contextual, fun _ _ => rfl⟩
  suffices s : Supplies (bandTheta C) F from ⟨bandTheta C, F, same, s.spread, ⟨‹_›, ‹_›, s.appendix,
    ⟨_, same.cover M₀, fun _ M le => (exists_extension (same.cover M₀) T₀ per₀ M (exists_restricts M _ le).choose_spec).imp fun _ => And.left⟩,
    fun E => let ⟨T, a, b, M, c, d⟩ := SlidingFunctions.Curves.exists_tower s.spread E; ⟨T, a, b, M, c, fun _ q h => (d _ q h).2⟩⟩,
    fun K _ r => (exists_extension (same.cover M₀) T₀ per₀ (same.cover K) ⟨r.1, r.2⟩).imp fun _ h => ⟨h.1, by rw [h.2]; exact DFunLike.ext _ _ fun _ => DFunLike.congr_fun gal _⟩⟩
  refine ⟨fun N lie => (curves (same.symm.cover N) lie).imp fun _ h => belongsTo h.1 h.2.1, composita, fun c m => ?_,
    ⟨fun Z N => (R Z (same.symm.cover N)).curve.energy, fun lie r => pull _ lie ⟨r.1, r.2⟩,
      fun N lie => (curves (same.symm.cover N) lie).imp fun _ h => ⟨belongsTo h.1 h.2.1, h.2.2⟩, _, _, towers (same.cover M₀) le_rfl⟩, fun p ε e => ?_⟩
  swap
  · obtain ⟨X, Y, x, y, act, s⟩ := s p ε e
    have k u {B : L.Sub Unit} (m : Θ.field B) := (same.symm.cover (bandTheta C).cover).apply_eq Θ.cover.toAbove (u := u) (u' := u) rfl m
    exact ⟨X, Y, same.field.ge x, same.field.ge y, fun u => ⟨(k u x).trans (act u).1, (k u y).trans (act u).2⟩, s⟩
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := c.1
  obtain ⟨Z, N, -, m⟩ := exists_cover_mem (bandTheta C).cover.toAbove E m
  obtain ⟨Z', M, t, le⟩ := composita _ fun _ => N
  exact ⟨Z', M, t, fun a => le 0 (m a)⟩

end FiniteCoverTheory.Join
