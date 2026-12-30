import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.S1.X
open ArtinSoluble ArtinAllFields Iwasawa Fld.Lev IsLocalRing
variable {p : ℕ} [hpr : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {k : Type} [Field k] [PComplete p k]

abbrev fv (η : F.G → ZMod p) : F.G → ℤ_[p] := fun g => ((η g).val : ℤ_[p])

def Null (S : F.Lev) (η : F.G → ZMod p) : Prop := η ∈ S.homs (ZMod p) ∧ ∀ g : F.G, IsOfFinOrder (S.toCl g) → η g = 0

theorem toZMod_padicLift (η : F.G → ZMod p) (g : F.G) : PadicInt.toZMod (fv η g) = η g := by
  rw [fv, map_natCast, ZMod.natCast_zmod_val]

theorem int_of (g : F.G) {f : F.G → ℤ_[p]} (hf : S.IsFn f) : S.int (of k (S.toCl g)) f = padicIntHom p k (f g) := by
  obtain ⟨c, rfl⟩ := hf
  rw [int_comp]; exact (measureIntegral_of c.2 _).trans rfl

theorem integral_mul_padicLift (hp : (p : k) = 0) (x y : Iwasawa k S.LevelClassGroup) {η : F.G → ZMod p} (h : η ∈ S.homs (ZMod p)) :
    S.int (x * y) (fv η) = S.int x (fv η) * S.int y 1 + S.int x 1 * S.int y (fv η) := by
  have := (isFn_val h).dvd_int_mul x y ![fv η, 1] ![1, fv η] p
    (Fin.forall_fin_two.2 ⟨⟨isFn_val h, isFn_one⟩, isFn_one, isFn_val h⟩)
    fun a b => Sd.p_dvd (by simp [-ZMod.natCast_val, fv, ZMod.natCast_zmod_val, h.1])
  rw [Fin.sum_univ_two, hp, zero_dvd_iff, sub_eq_zero] at this
  simpa [-ZMod.natCast_val] using this

theorem int_mul_fv₂ (hp : (p : k) = 0) (x y : Iwasawa k S.LevelClassGroup) {η η' : F.G → ZMod p} (h : η ∈ S.homs (ZMod p))
    (h' : η' ∈ S.homs (ZMod p)) :
    S.int (x * y) (fv η * fv η') = S.int x (fv η * fv η') * S.int y 1 + S.int x (fv η) * S.int y (fv η')
      + S.int x (fv η') * S.int y (fv η) + S.int x 1 * S.int y (fv η * fv η') := by
  have := ((isFn_val h).mul (isFn_val h')).dvd_int_mul x y ![fv η * fv η', fv η, fv η', 1] ![1, fv η', fv η, fv η * fv η'] p
    (by simp [Fin.forall_fin_succ, isFn_val h, isFn_val h', (isFn_val h).mul (isFn_val h'), isFn_one])
    fun a b => Sd.p_dvd (by simp [-ZMod.natCast_val, Fin.sum_univ_four, fv, ZMod.natCast_zmod_val, h.1, h'.1]; ring)
  rw [Fin.sum_univ_four, hp, zero_dvd_iff, sub_eq_zero] at this
  simpa [-ZMod.natCast_val] using this

theorem int_tors (hp : (p : k) = 0) {x : Iwasawa k S.LevelClassGroup} (hx : x ∈ tors k S.LevelClassGroup) :
    S.int x 1 = 0 ∧ (∀ η, Null S η → S.int x (fv η) = 0) ∧ ∀ η η', Null S η → Null S η' → S.int x (fv η * fv η') = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := toCl_surjective F.G S.set a
    have e : ∀ f, S.IsFn f → S.int (of k (S.toCl g) - 1) f = padicIntHom p k (f g) - padicIntHom p k (f 1) := fun f hf => by
      have one : (1 : Iwasawa k S.LevelClassGroup) = of k (S.toCl 1) := by rw [_root_.map_one, _root_.map_one]
      rw [one, ← int_of g hf, ← int_of 1 hf]
      exact eq_sub_of_add_eq ((moment_add_left _ _ hf.continuous).symm.trans (by rw [sub_add_cancel]; rfl))
    have z : ∀ η, Null S η → η g = 0 ∧ η 1 = 0 := fun η h => ⟨h.2 g ha, h.2 1 (by rw [_root_.map_one]; exact .one)⟩
    refine ⟨by rw [e 1 isFn_one]; simp, fun η h => ?_, fun η η' h h' => ?_⟩
    · rw [e _ (isFn_val h.1)]; simp [-ZMod.natCast_val, fv, z η h]
    · rw [e _ ((isFn_val h.1).mul (isFn_val h'.1))]; simp [-ZMod.natCast_val, fv, z η h]
  | zero =>
    exact ⟨moment_zero_left isFn_one.continuous, fun η h => moment_zero_left (isFn_val h.1).continuous,
      fun η η' h h' => moment_zero_left ((isFn_val h.1).mul (isFn_val h'.1)).continuous⟩
  | add x y _ _ a b =>
    refine ⟨?_, fun η h => ?_, fun η η' h h' => ?_⟩
    · rw [show S.int (x + y) 1 = _ from moment_add_left _ _ isFn_one.continuous]; exact (congrArg₂ (· + ·) a.1 b.1).trans (add_zero 0)
    · rw [show S.int (x + y) (fv η) = _ from moment_add_left _ _ (isFn_val h.1).continuous]
      exact (congrArg₂ (· + ·) (a.2.1 η h) (b.2.1 η h)).trans (add_zero 0)
    · rw [show S.int (x + y) (fv η * fv η') = _ from moment_add_left _ _ ((isFn_val h.1).mul (isFn_val h'.1)).continuous]
      exact (congrArg₂ (· + ·) (a.2.2 η η' h h') (b.2.2 η η' h h')).trans (add_zero 0)
  | smul c x _ ih =>
    rw [smul_eq_mul]
    refine ⟨by rw [Fld.Lev.int_one, map_mul, ← Fld.Lev.int_one (S := S) x, ih.1, mul_zero], fun η h => ?_, fun η η' h h' => ?_⟩
    · rw [integral_mul_padicLift hp c x h.1, ih.1, ih.2.1 η h]; ring
    · rw [int_mul_fv₂ hp c x h.1 h'.1, ih.1, ih.2.1 η h, ih.2.1 η' h', ih.2.2 η η' h h']; ring

theorem int_taylor_int (hp : (p : k) = 0) (μ : Iwasawa k S.LevelClassGroup) {f f' : F.G → ℤ_[p]} (hf : S.IsFn f) (hf' : S.IsFn f') :
    S.int (S.int ((Pt.univ k S.LevelClassGroup).taylor μ) f) f' = S.int μ (f * f') := by
  have t : RingHom.id _ = Pt.taylor (aug k S.LevelClassGroup).toRingHom := ringHom_ext' (IsLocalRing.maximalIdeal _) (PComplete.mem_maximalIdeal p _)
    (fun g u => by simpa using u.map (aug k _)) (by simp) (by simp [Pt.taylor_of, Pt.coe_chr])
  have m := moment_moment_taylor₂ μ hf.continuous hf'.continuous (aug k S.LevelClassGroup).toRingHom
  rw [← t] at m
  exact m

theorem second_order (hp : (p : k) = 0) {μ : Iwasawa k S.LevelClassGroup} (h1 : S.int μ 1 = 0) {f : F.G → ℤ_[p]} (hf : S.IsFn f)
    (hm : S.int ((Pt.univ k S.LevelClassGroup).taylor μ) f ∈ Ideal.span {μ} ⊔ tors k S.LevelClassGroup) :
    ∃ (h0 : k) (h : (F.G → ZMod p) → k), (∀ η, Null S η → S.int μ (f * fv η) = h0 * S.int μ (fv η)) ∧
      ∀ η η', Null S η → Null S η' → S.int μ (f * (fv η * fv η')) =
        h0 * S.int μ (fv η * fv η') + h η * S.int μ (fv η') + h η' * S.int μ (fv η) := by
  rw [Ideal.mem_span_singleton_sup] at hm
  obtain ⟨a, τ, hτ, e⟩ := hm
  obtain ⟨-, z1, z2⟩ := int_tors hp hτ
  refine ⟨S.int a 1, fun η => S.int a (fv η), fun η h => ?_, fun η η' h h' => ?_⟩
  · rw [← int_taylor_int hp μ hf (isFn_val h.1), ← e,
      show S.int (a * μ + τ) (fv η) = _ from moment_add_left _ _ (isFn_val h.1).continuous]
    calc _ = S.int (a * μ) (fv η) + 0 := congrArg₂ (· + ·) rfl (z1 η h)
      _ = _ := by rw [integral_mul_padicLift hp a μ h.1, h1]; ring
  · rw [← int_taylor_int hp μ hf ((isFn_val h.1).mul (isFn_val h'.1)), ← e,
      show S.int (a * μ + τ) (fv η * fv η') = _ from moment_add_left _ _ ((isFn_val h.1).mul (isFn_val h'.1)).continuous]
    calc _ = S.int (a * μ) (fv η * fv η') + 0 := congrArg₂ (· + ·) rfl (z2 η η' h h')
      _ = _ := by rw [int_mul_fv₂ hp a μ h.1 h'.1, h1]; ring

end ArtinAllFields.CyclicPatchedModules.S1.X
