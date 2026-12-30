import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.DivisorCodimension
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open LocalRingUniversalProperty IsLocalRing
variable {R U : Type} [CommRing R] [CommRing U] {J 𝔭 : Ideal R} {Y 𝔮 : Ideal U} {I : ℕ → Ideal R} {G : ℕ → Ideal U} {f : R →+* U} {w α β : R}

theorem regular_down (h : RegAt J 𝔭) (q : Y.IsPrime) (c : codim J 𝔭 ≤ 1) (e : Y.comap f = J) (e' : 𝔮.comap f = 𝔭) (p : 𝔮.IsPrime) (l : Y ≤ 𝔮)
    (hβ : β ∉ J) {a u} (hu : u ∉ 𝔮) (k : u * f α - a * f β ∈ Y) : ∃ a, ∃ u ∉ 𝔭, u * α - a * β ∈ J := by
  obtain ⟨A, _, _, _, φ, g⟩ := exists_germ h
  have z {r} : φ r = 0 ↔ r ∈ J := ⟨fun k => sat_le (e ▸ q.comap f) le_rfl h.le (g.ker.1 k), g.zero⟩
  obtain ⟨π, m, le⟩ := RankInduction₂.Purity₃.ClearPoints.principal g h.1 h.le le_rfl c
  rw [g.max] at m le
  have pr : (maximalIdeal A).IsPrincipal := ⟨π, le.antisymm ((Ideal.span_singleton_le_iff_mem _).2 m)⟩
  have : ValuationRing A := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 5 2).1 pr
  have key {α β} (d : φ β ∣ φ α) : ∃ a, ∃ u ∉ 𝔭, u * α - a * β ∈ J := by
    obtain ⟨x, d⟩ := d
    obtain ⟨a, u, hu, k⟩ := g.surj x
    exact ⟨a, u, hu, z.1 (by simp only [map_sub, map_mul, d, ← k]; ring)⟩
  refine (ValuationRing.dvd_total (φ β) (φ α)).elim key fun d => ?_
  obtain ⟨x, v, hv, d⟩ := key d
  refine ⟨v, x, fun hx => ?_, of_eq (neg_mem d)⟩
  subst e e'
  have : (u * f v - a * f x) * f β ∈ Y := of_eq (add_mem (Y.mul_mem_left u (Ideal.mem_comap.1 d)) (Y.mul_mem_left (f x) k)) (by simp only [map_sub, map_mul]; ring)
  exact p.mul_notMem hu hv (of_eq (add_mem (l ((q.mem_or_mem this).resolve_right hβ)) (𝔮.mul_mem_left a (Ideal.mem_comap.1 hx))))

theorem hartogs (h : IsRibbon w I J) (g : IsRibbon (f w) G Y) (e : Y.comap f = J) (l : ∀ m, I m ≤ (G m).comap f) (reg : RegAt J 𝔭) (fl : FlatAt w I 𝔭)
    (hβ : β ∉ J) {m} (H : InCodimOne J 𝔭 fun 𝔯 => ∃ 𝔮 : Ideal U, 𝔮.IsPrime ∧ Y ≤ 𝔮 ∧ 𝔮.comap f = 𝔯 ∧ FlatAt (f w) G 𝔮 ∧ ∃ a, ∃ u ∉ 𝔮, u * f α - a * f β ∈ G m) :
    ∃ a, ∃ u ∉ 𝔭, u * α - a * β ∈ I m := by
  suffices ∀ k ≤ m, ∃ a, ∃ u ∉ 𝔭, u * α - a * β ∈ I k from this m le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨0, 1, reg.1.one_notMem, h.zero.ge trivial⟩
  | succ k ih =>
    obtain ⟨a, u, hu, hr⟩ := ih (by omega)
    obtain ⟨a₀, b₀, hb₀, j⟩ := h.defAt_jet hr fl reg.1
    suffices DefAt (fun a' b' => b' * a₀ - a' * β ∈ J) 𝔭 by
      obtain ⟨a', b', hb', d⟩ := this
      exact ⟨b' * b₀ * a + w ^ k * a', b' * b₀ * u, reg.1.mul_notMem (reg.1.mul_notMem hb' hb₀) hu,
        of_eq (add_mem (Ideal.mul_mem_left _ b' j) ((h.pow_mul k 1 _).2 (h.one.ge d)))⟩
    refine reg.hartogs h.1 ⟨a₀, β, hβ, fun a' b' => ⟨fun d => of_eq (neg_mem d), fun d => of_eq (neg_mem d)⟩⟩ fun 𝔯 pr ge le c => ?_
    obtain ⟨𝔮, p, lY, e', fG, a', u', hu', d⟩ := H 𝔯 pr ge le c
    have s : f u * a' - u' * f a ∈ G k := g.cancel _ _ (f β) (fun x => hβ (e.le x)) <|
      of_eq (sub_mem (Ideal.mul_mem_left _ u' (Ideal.mem_comap.1 (l _ hr))) (Ideal.mul_mem_left _ (f u) (g.anti (by omega) d))) (by simp only [map_sub, map_mul]; ring)
    obtain ⟨a₁, b₁, hb₁, j₁⟩ := g.defAt_jet s fG p
    refine regular_down (a := f b₀ * a₁) (reg.mono pr ge le) g.1 c e e' p lY hβ (p.mul_notMem hb₁ hu') (g.one.le ((g.pow_mul k 1 _).1 ?_))
    exact of_eq (sub_mem (add_mem (Ideal.mul_mem_left _ (f b₀ * f β) j₁) (Ideal.mul_mem_left _ (b₁ * f b₀ * f u) (g.anti hk d)))
      (Ideal.mul_mem_left _ (b₁ * u') (Ideal.mem_comap.1 (l _ j)))) (by simp only [map_sub, map_mul, map_pow]; ring)

end ArtinAllFields.EF.Rat.ThinPolynomials
