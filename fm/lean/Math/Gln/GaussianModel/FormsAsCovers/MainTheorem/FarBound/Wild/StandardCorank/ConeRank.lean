import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LiftLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.DeformedHeart

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Lift

open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes Real Robustness.Ranks FormsAsCovers.Language GenericFibreTheory.Rational ZeroObject
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {s : Class D} {O F : D} {φ : ℝ} (m : φ ∈ Set.Icc (-(1 / 10)) (1 / 10)) (g : O ⟶ F) (o : s.Has O)
include m o

theorem Class.Quot.proj_le (Q : s.Quot F) (z : g ≫ Q.q = 0) : s.σ.proj φ Q.M ≤ s.σ.rk φ (cone g) := by
  have := pi_gt_d2; obtain ⟨_, _⟩ := m
  obtain ⟨u, e⟩ := Q.tri.lift g z
  have l := s.σ.rk_le₃ ((ext_comp e).of_iso (.refl _) (.refl _) Q.tri.coneIso) φ
  rw [s.σ.rk_of_below ((ext_cone u).below₃ o.1.2 Q.sub.1.2), ← s.σ.rk_hi (a := φ - π / 2), s.σ.rk_eq_proj (Q.has.1.2.between_hi _).mono] at l
  have p := s.σ.rk_nonneg (φ - π) (s.σ.lo (φ - π / 2) Q.M)
  have neg Y : s.σ.proj (φ - π) Y = -s.σ.proj φ Y := by simp [Stability.proj, Complex.exp_re, Complex.exp_im]; ring
  rw [s.σ.rk_eq_proj (Q.has.1.1.between_lo _).mono, neg] at p
  linarith [s.σ.proj_additive φ (s.σ.isExt (φ - π / 2) Q.M)]

theorem Class.exists_rk (y : s.Has F) : ∃ Q : s.Quot F, g ≫ Q.q = 0 ∧ s.σ.rk φ (cone g) = s.σ.proj φ Q.M := by
  have := pi_gt_d2; have := pi_lt_d2; obtain ⟨_, _⟩ := m
  have c := s.right (ext_cone g) o.unit y.unit
  have b := ((ext_cone g).below₃ o.1.2 y.1.2).between_hi (φ - π / 2)
  obtain ⟨N, i, t⟩ := IsTri.cocone (toCone g ≫ s.σ.hiπ (φ - π / 2) _)
  have e : IsExt O N (s.σ.lo (φ - π / 2) (cone g)) := ⟨_, _, _, (Triangulated.someOctahedron' rfl (tri_cone g).choose_spec (s.σ.isTri ..).choose_spec t.choose_spec).mem⟩
  have k := y.gap t.isExt (s.left t.isExt y.unit (s.right (s.σ.isExt ..) (s.cut _ c) c)) (e.below₂ o.1.2 (s.σ.below_lo ..).mono) b.1.mono
  exact ⟨⟨t, k.1, k.2⟩, by simp [reassoc_of% (tri_cone g).zero], (s.σ.rk_hi _).symm.trans (s.σ.rk_eq_proj b.mono)⟩

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {D : Support A} {F : 𝔸.Mod R} {e φ ρ : ℝ} {X : Ops (Sym A) (Spaces R)}

namespace Support
variable (n : D.Near X.e F e) (f : X ⟶ X)

structure Roof where
  {O : 𝔸.Mod R}
  (j g : O ⟶ F)
  w : X.obj ⟶ (D.rule R).A.obj O
  narrow : (D.σ R).Between (-(1 / 5)) (1 / 5) F
  has : (D.cls R).Has O
  spans : (D.cls R).Spans (D.rule R).A w
  left : w ≫ (D.rule R).A.map j = n.fst
  right : w ≫ (D.rule R).A.map g = f.f ≫ n.fst
  small : (D.σ R).mass (cone j) ≤ (D.rule R).K ^ 2 * e
  dense : len (tgt ((pencil D.charts).obj X)) ≤ reach (arrow ((pencil D.charts).obj X)) + 2 * ((D.rule R).K + 1) * e

theorem Near.nonempty_graphSpan (narrow : (D.σ R).Between (-(1 / 5)) (1 / 5) F) : Nonempty (Roof n f) := by
  have reg := regular n.has narrow n.reg
  have := pi_gt_three; have e0 := n.nonneg
  have big : 1 ≤ (D.rule R).K := one_le_mul_of_one_le_of_one_le (by norm_num) (D.window R).one_le
  obtain ⟨Q, w, spans, a, b, width⟩ := Scene.exists_graph (s := (D.rule R).toScene) n.fst (f.f ≫ n.fst) reg.has reg.has
  have short := le_of_abs_le ((abs_len_sub_le ((n.hom le_rfl).app .one)).trans (n.snd_le _))
  replace width : _ ≤ reach (arrow ((pencil D.charts).obj X)) := (width.trans (congrArg reach (funext fun i => by
    refine (biprod.hom_ext _ _ ?_ ?_).symm <;> rw [Category.assoc]
    · erw [biprod.lift_fst, biprod.lift_fst]; exact arrow_comm (n.hom le_rfl) i
    · erw [biprod.lift_snd, biprod.lift_snd]; exact arrow_comm ((pencil _).map f ≫ n.hom le_rfl) i))).trans_le
    (reach_comp_le _ (biprod.lift ((n.hom le_rfl).app .one) (((pencil _).map f ≫ n.hom le_rfl).app .one)))
  obtain ⟨O, u, low, le⟩ := reg.key (Q.i ≫ biprod.fst) Q.sub spans
  grw [width, a, sub_le_iff_le_add'.2 n.fst_le] at le
  have dense : 0 ≤ reach (arrow ((pencil D.charts).obj X)) - len ((D.rule R).B.obj F) + (D.rule R).K * (e + e) :=
    nonneg_of_mul_nonneg_right (by linarith only [le, (D.rule R).σ.mass_nonneg (cone (u ≫ Q.i ≫ biprod.fst))]) (one_pos.trans_le big)
  change _ - len ((D.rule R).B.obj F) ≤ _ at short
  grw [reach_le_len, short] at le
  have t := (D.σ R).isTri (-(17 / 10)) Q.N
  have fac (p : Q.N ⟶ F) := t.desc p (((D.σ R).below_lo ..).perp narrow.1 (by norm_num) _)
  obtain ⟨⟨j, hj⟩, g, hg⟩ := And.intro (fac (Q.i ≫ biprod.fst)) (fac (Q.i ≫ biprod.snd))
  refine ⟨j, g, _, narrow, ⟨(Q.sub.1.2.between_hi _).mono, (Class.mem_cut _ Q.sub.2).2⟩, spans.quot t ((D.σ R).below_lo ..).mono,
    by rw [Category.assoc, ← Functor.map_comp, hj, a], by rw [Category.assoc, ← Functor.map_comp, hg, b], ?_, by linarith only [short, dense]⟩
  have x := ext_comp ((Category.assoc ..).trans (u ≫= hj))
  have c : (D.σ R).below (-(7 / 4)) (cone (u ≫ (D.σ R).hiπ (-(17 / 10)) Q.N)) := (ext_comp rfl).below₂ low
    ((((D.σ R).below_lo (-(17 / 10)) Q.N).shift 1 (θ := -(7 / 4))).of_iso t.rot.choose_spec.coneIso.symm)
  have high : (D.σ R).above (-(17 / 10)) ((cone j)⟦(-1 : ℤ)⟧) := (ext_cone j).inv.above₁ ((D.σ R).above_hi ..) narrow.1.mono
  have m := hi_ext (D.σ R) x.inv.inv (-(7 / 4)) (-(17 / 10))
  grw [(D.σ R).mass_hi_eq_zero.2 c, (D.σ R).mass_hi_le (-(7 / 4))] at m
  have k := (D.σ R).mass_cuts ((D.σ R).cuts (-(17 / 10)) ((cone j)⟦(-1 : ℤ)⟧))
  simp only [Stability.mass_shift, (D.σ R).mass_lo_eq_zero.2 high] at m k
  change _ * (D.σ R).mass _ ≤ _ at le
  nlinarith only [m, k, le, mul_le_mul_of_nonneg_right (le_self_pow₀ big two_ne_zero) e0, mul_nonneg (sq_nonneg (D.rule R).K) e0]

variable {n f} in
theorem Roof.abs_le (x : Roof n f) {t} (h : (D.cls R).IsTest t) (m : φ ∈ Set.Icc (-(1 / 10)) (1 / 10)) (pos : 0 ≤ ρ) (eq : ∀ Y, (D.cls R).ν t Y = ρ * (D.σ R).proj φ Y) :
    |D.length t (cokernel f) - ρ * (D.σ R).rk φ (cone x.g)| ≤ ((D.rule R).K + 2 * (D.rule R).K ^ 2) * (2 * e) := by
  have e0 := n.nonneg
  have reg := regular n.has x.narrow n.reg
  have zero (Q : (D.cls R).Quot F) : x.g ≫ Q.q = 0 ↔ f.f ≫ n.fst ≫ (D.rule R).A.map Q.q = 0 := by
    rw [← Category.assoc, ← x.right, Category.assoc, ← Functor.map_comp]
    exact ⟨fun z => by simp [z], x.spans Q.has.unit Q.has.1.1 _⟩
  let p := (pencil D.charts).map f
  rw [length, (Rule.isSylvester (s := D.rule R) h).congr (PreservesCokernel.iso (pencil D.charts) f), abs_sub_le_iff]
  refine ⟨le_of_forall_pos_le_add fun ε _ => ?_, le_of_forall_pos_le_add fun ε _ => ?_⟩
  · have near : (D.rule R).Near (n.hom le_rfl) _ := ⟨regular n.has x.narrow fun k l => (n.reg k l).trans (by linarith),
      n.fst_le.trans (add_le_add le_rfl (by linarith)), n.snd_le _⟩
    obtain ⟨Q, l, z⟩ := Rule.exists_quot (s := D.rule R) h (cokernel.π p) reg.has (n.hom le_rfl) (lt_add_of_pos_right _ ‹0 < ε›)
    linarith [near.size_le h, h.ν_quot reg.has Q, eq Q.M,
      mul_le_mul_of_nonneg_left (Q.proj_le m x.g x.has ((zero Q).2 (z _ (congr_app (cokernel.condition p) .zero)))) pos]
  obtain ⟨Q, z, k⟩ := Class.exists_rk m x.g x.has reg.has
  obtain ⟨S, w, hw, spans⟩ := Scene.exists_span (s := (D.rule R).toScene) (n.fst ≫ (D.rule R).A.map Q.q) Q.has
  obtain ⟨N, i, tri, sub⟩ := Q.exists_quot reg.has S
  have rest := reg.quot_le h ⟨tri, sub, S.has⟩ (v := n.fst) (by rw [Functor.map_comp, ← Category.assoc, ← hw, Category.assoc, ← Functor.map_comp, S.tri.zero]; simp)
  have := (D.rule R).first.mono S.tri S.has.1.1.mono; have := (D.rule R).second.mono S.tri S.has.1.1.mono
  have big : 1 ≤ (D.rule R).K := one_le_mul_of_one_le_of_one_le (by norm_num) (D.window R).one_le
  obtain ⟨v, (hv : (cokernel.π p).app _ ≫ v = w)⟩ := (exact_app p .zero).desc' w
    (zero_of_comp_mono ((D.rule R).A.map S.i) (by rw [Category.assoc, hw]; exact (zero Q).1 z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (pencil D.charts).obj X ⟶ parallelFamily (D.act Q.M), ψ.app .zero = _ := ⟨n.hom le_rfl ≫ rowsMap n.has Q.has.2 Q.q, hw.symm⟩
  let u := biprod.lift ((cokernel.π p).app .one) (ψ.app .one)
  have width : (D.rule R).width (arrow (cokernel p)) v ≤ rank u := by
    rw [← Scene.width_epi ((cokernel.π p).app .zero), hv]
    refine (reach_comp_mono _ (biprod.map (𝟙 _) ((D.rule R).B.map S.i))).ge.trans (reach_le u fun i => ⟨arrow _ i, ?_⟩)
    rw [Scene.graph_map (s := (D.rule R).toScene) S.sub.unit Q.has.unit, ← hψ]
    exact biprod.hom_ext _ _ (by simpa [u] using arrow_comm (cokernel.π p) i) (by simpa [u] using arrow_comm ψ i)
  have a := reach_add_rank (f := arrow ((pencil D.charts).obj X)) (p.app .one ≫ u) fun i => by
    have : p.app .zero ≫ ψ.app .zero = 0 := by rw [hψ, hw]; exact (zero Q).1 z
    apply biprod.hom_ext <;> simp only [u, Category.assoc, biprod.lift_fst, biprod.lift_snd, ← NatTrans.comp_app, arrow_comm] <;> simp [this]
  have b := rank_frobenius (p.app .one) (𝟙 _) u
  simp only [Category.comp_id, Category.id_comp, rank_of_epi (𝟙 _)] at b
  have best := Rule.le_size (s := D.rule R) h ⟨v, S.sub, .of_comp (hv ▸ spans)⟩
  unfold Rule.Probe.value at best
  grw [width, show rank u ≤ len (tgt (cokernel p)) + 2 * ((D.rule R).K + 1) * e by linarith only [a, b, x.dense, len_coker p .one]] at best
  grw [sub_le_iff_le_add'.2 n.fst_le] at rest
  rw [k, ← eq, h.ν_quot Q.has S]
  linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ big two_ne_zero) e0]

end Support
end FormsAsCovers.Summit.Far.Lift
