import Gln.GaussianModel.ArthurParameters.Chow.Main
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.CoreEmbedding

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective] {T : Cut.Cone k} (ψ : Cut.Chart X T)

theorem exists_chart_coords (v : T.B.Coords k) : ∃ w : X.Coords k, v.pt ∈ T.B.zeros T.core →
    ψ.pt v.pt = w.pt ∧ ∀ {b s m}, T.B.Approx (ψ.ring b) 1 s m → v.eval s * w.eval b = v.eval m := by
  by_cases z : v.pt ∈ T.B.zeros T.core
  swap; exact ⟨(Point.exists_coords_ne (ψ.pt v.pt).ideal.one_notMem).choose, (absurd · z)⟩
  choose s no m app using fun b => exists_approx (ψ.ring b) 1 v.pt
  have ne (b) := mt (v.mem_pt (s b).mem).2 (no b)
  obtain ⟨c, val⟩ : ∃ c : X.A → k, ∀ {b t n}, T.B.Approx (ψ.ring b) 1 t n → v.eval t * c b = v.eval n := by
    refine ⟨fun b => v.eval (m b) / v.eval (s b).val, fun {b t n} h => ?_⟩
    obtain ⟨r, nr, e⟩ := (app b).compat h v.pt
    have := (v.mem_zeros).1 z _ (by simpa using e : r.val * (t * m b - (s b).val * n) ∈ T.core)
    rw [mul_div_assoc', div_eq_iff (ne b), mul_comm (v.eval n)]
    simpa [mt (v.mem_pt r.mem).2 nr, sub_eq_zero] using this
  have const (a : k) : c (algebraMap k _ a) = a := by
    have h := approx_toFormal (X := T.B) (I := T.core) (1 : T.B.A) 1 1
    rw [one_smul] at h
    simpa using val (b := algebraMap k _ a) (t := 1) (n := a • 1) (by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, ← algebraMap_smul T.B.A a, ← algebraMap_smul T.B.A a (1 : T.B.A)]
      exact h.smul _)
  let φ : X.A →ₐ[k] k := ⟨⟨⟨⟨c, by simpa using const 1⟩, fun a b => mul_left_cancel₀ (mul_ne_zero (ne a) (ne b)) (by
    have := val (map_mul ψ.ring a b ▸ (app a).mul (app b))
    rw [map_mul, map_mul, ← val (app a), ← val (app b)] at this; linear_combination this)⟩, by simpa using const 0,
    fun a b => mul_left_cancel₀ (mul_ne_zero (ne a) (ne b)) (by
      have := val (map_add ψ.ring a b ▸ ((app a).mul_left (s b).val).add ((app b).mul_right (s a).val))
      simp only [smul_eq_mul, map_add, map_mul, ← val (app a), ← val (app b)] at this; linear_combination this)⟩, const⟩
  have mem (a : X.Form) : a.val ∈ (ψ.pt v.pt).ideal ↔ c a.val = 0 := by
    obtain ⟨s, no, m, d, h⟩ := Mod.exists_approx (ψ.map_mem a.mem) 1 v.pt
    simp [ψ.mem_pt z no h, v.mem_pt d, ← val h, mt (v.mem_pt s.mem).2 no]
  obtain ⟨a, irr, n⟩ := (ψ.pt v.pt).exists_form
  let w : X.Coords k := ⟨φ, fun l => n ((mem a).2 (l irr))⟩
  exact ⟨w, fun _ => ⟨Point.ext_forms fun a => (mem a).trans (w.mem_pt a.mem).symm, val⟩⟩

theorem exists_isLift_chart : ∃ Φ, IsLift (T.B.zeros T.core) ψ.pt ψ.deg Φ ∧
    ∀ v : T.B.Coords k, v.pt ∈ T.B.zeros T.core → ∀ {b s m}, T.B.Approx (ψ.ring b) 1 s m → v.eval s * (Φ v).eval b = v.eval m := by
  choose Φ h using exists_chart_coords ψ
  have up : IsUpperSet (T.B.zeros T.core) := fun _ _ l m => mem_zeros_of_le m l
  obtain ⟨f, l⟩ := exists_isLift (e := ψ.deg) (Φ := Φ) up fun a => ⟨fun {v w} χ z e => by
    obtain ⟨s, no, m, d, app⟩ := Mod.exists_approx (ψ.map_mem a.mem) 1 v.pt
    have := (h w (Coords.pt_eq_iff.2 ⟨χ, e⟩ ▸ z)).2 app
    rw [e _ _ s.mem, e _ _ d, ← (h v z).2 app, χ.map_add_eq_mul] at this
    exact mul_left_cancel₀ (mul_ne_zero (χ.val_isUnit s.deg).ne_zero (mt (v.mem_pt s.mem).2 no)) (by linear_combination this), fun R _ _ _ _ u top ⟨x, z, kill⟩ => by
    let J : Ideal R := ⟨⟨⟨{t | ∃ r, ∀ (φ : R →ₐ[k] k) (v : T.B.Coords k), v.eval = φ.comp u → φ t * (Φ v).eval a.val = φ r},
      fun ⟨r, p⟩ ⟨s, q⟩ => ⟨r + s, fun φ v e => by simp [add_mul, p φ v e, q φ v e]⟩⟩, 0, by simp⟩, fun c _ ⟨r, p⟩ => ⟨c * r, fun φ v e => by simp [mul_assoc, p φ v e]⟩⟩
    obtain ⟨r, e⟩ : 1 ∈ J := (Ideal.eq_top_iff_one J).1 <| Ideal.radical_eq_top.1 <| top_le_iff.1 <| top.ge.trans <| Ideal.map_le_iff_le_comap.2 fun s irr => by
      obtain ⟨n, m, app⟩ := exists_approx_pow (ψ.ring a.val) 1 (Ideal.le_radical irr)
      exact ⟨n, u m, fun φ v e => by simpa [e] using (h v (v.mem_zeros.2 fun b c => by simp [e, kill b (z c)])).2 app⟩
    exact ⟨r, by simpa using e⟩⟩
  have eq {y} (z : y ∈ T.B.zeros T.core) (c : IsMax y) : f y = ψ.pt y := by obtain ⟨v, rfl⟩ := Point.exists_coords c; rw [l.pt v z, (h v z).1]
  refine ⟨Φ, ⟨l.congr fun y z => le_antisymm (mem_of_closed isClosed_Ici fun x le c => ?_) (mem_of_closed isClosed_Ici fun x le c => ?_),
    fun v z => (h v z).1, l.forms⟩, fun v z => (h v z).2⟩
  · obtain ⟨w, a, rfl⟩ := ψ.exists_ge z le
    exact (l.le z a).trans_eq (eq (up a z) (ψ.isMax_of_pt (up a z) c))
  · obtain ⟨w, a, d, rfl⟩ := l.exists_closed z le c
    exact (ψ.pt_mono z a).trans_eq (eq (up a z) d).symm

theorem isMap_chart : IsMap (T.B.zeros T.core) ψ.pt := have ⟨_, l, _⟩ := exists_isLift_chart ψ; l.1

theorem push_chart_chern (g) {z} (o : z ∈ on (T.B.zeros T.core)) : push ψ.pt (chern (ψ.deg g) z) ≡ chern g (push ψ.pt z) [SMOD rat ψ.core] := by
  obtain ⟨_, l, -⟩ := exists_isLift_chart ψ
  simpa only [one_nsmul] using l.isRootLift.push_chern (T := ψ.core) (mapsTo_image _ _) ψ.isUpperSet_core g o

end ArthurParameters.Chow
