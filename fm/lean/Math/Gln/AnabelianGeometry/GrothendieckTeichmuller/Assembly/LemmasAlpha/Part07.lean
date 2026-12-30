import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part04
noncomputable section
open Filter Topology Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
open PadicSections.GrothendieckTeichmullerTheory.X
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (y : K × K)
def kV : Set K := (fun g : K[X] => g.eval y.1) '' D.Gr ∪ (fun l : K × K[X] => l.2.eval y.1 / (y.1 - l.1)) '' D.Pl
instance : Finite (kV D y) := ((D.Gr.finite_toSet.image _).union (D.Pl.finite_toSet.image _)).to_subtype
instance : Nontrivial (kV D y) := ⟨⟨_, Or.inl ⟨_, D.mem.1, rfl⟩⟩, ⟨_, Or.inl ⟨_, D.mem.2.1, rfl⟩⟩, by simp⟩
abbrev kC (ι : K →+* ℂ) : PlaneConfiguration (kV D y) := cf ι (Function.Embedding.subtype (· ∈ kV D y))
variable {D y}
theorem line (l : BaseFacts) (typ : D.IsGenericBasePoint y) {ι : K →+* ℂ} (a : SurfaceSideData D ι y) (o : Option D.Gr) :
    ∃ (e : C(PuncturedLine (kC D y ι), FormSurface ι D.SurfaceFormSet)) (w : PuncturedLine (kC D y ι)), (∀ p, (e p).1 = (ι y.1, p.1)) ∧ w.1 = ι y.2 ∧
      ∃ z ∈ ProfiniteFundamentalGroup w, IsClusterTwist (cuspCondition₂ none (o.map fun g => some ⟨_, Or.inl ⟨g.1, g.2, rfl⟩⟩)) (inc _ w) (profinitePathMap (inc _) z) ∧
        IsMeridianOfCurve a (o.map Subtype.val) (a.Φ (profinitePathMap e z)) := by
  have t0 := (inS D ι _ _).1 (fv_ne_zero_of_typ typ ι)
  have iff : ∀ p, p ∉ Set.range (kC D y ι).1 ↔ ∀ g ∈ D.SurfaceFormSet, fv ι g (ι y.1, p) ≠ 0 := fun p => by
    have n : ∀ x ∈ D.Pl, ι y.1 - ι x.1 ≠ 0 := fun x hx => sub_ne_zero.2 (t0.1 _ (D.sl _ hx).1)
    rw [inS]
    constructor
    · refine fun h => ⟨t0.1, fun g hg e => h ⟨⟨_, Or.inl ⟨g, hg, rfl⟩⟩, ?_⟩,
        fun x hx e => h ⟨⟨_, Or.inr ⟨x, hx, rfl⟩⟩, ?_⟩⟩
      · rw [e, eval₂_at_apply]; rfl
      · change ι (_ / _) = p
        rw [map_div₀, map_sub, div_eq_iff (n x hx), ← eval₂_at_apply]; linear_combination -e
    · rintro ⟨-, h1, h2⟩ ⟨⟨_, ⟨g, hg, rfl⟩ | ⟨x, hx, rfl⟩⟩, e⟩
      · exact h1 g hg (by rw [← e, eval₂_at_apply]; rfl)
      · change ι (_ / _) = p at e
        rw [map_div₀, map_sub, div_eq_iff (n x hx), ← eval₂_at_apply] at e
        exact h2 x hx (by linear_combination -e)
  let e : C(PuncturedLine (kC D y ι), FormSurface ι D.SurfaceFormSet) := ⟨fun p => ⟨(ι y.1, p.1), (iff _).1 p.2⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  let w : PuncturedLine (kC D y ι) := ⟨ι y.2, (iff _).2 (fv_ne_zero_of_typ typ ι)⟩
  have ew : e w = a.b := Subtype.ext a.hb.symm
  have hg : (o.map Subtype.val).getD 0 ∈ D.Gr := by cases o; exacts [D.mem.1, Subtype.property _]
  obtain ⟨ε, tube, (ε0 : 0 < ε)⟩ := ((eventually_fv_tb_ne_zero typ ι _ hg).and self_mem_nhdsWithin).exists
  have εn : (ε : ℂ) ≠ 0 := by exact_mod_cast ε0.ne'
  have tu := fun η h0 h1 => (iff _).2 (tube.self_of_nhds η h0 h1)
  let γ : C(unitInterval, PuncturedLine (kC D y ι)) := ⟨fun s => ⟨_, tu (ε * unitCirclePoint₂ s) (mul_ne_zero εn (unitCirclePoint_ne_zero₂ _))
      (by simp [norm_unitCirclePoint_eq_one₂, abs_of_pos ε0])⟩, by
    refine Continuous.subtype_mk ?_ _
    cases o
    · exact Continuous.inv₀ (by fun_prop) fun s => mul_ne_zero εn (unitCirclePoint_ne_zero₂ _)
    · exact continuous_const.add (by fun_prop)⟩
  have := (l.b.cn _).2.2 (kC D y ι)
  obtain ⟨π, hπ⟩ : ∃ π, π ∈ P w (γ 0) := ⟨_, cls_mem (PathConnectedSpace.somePath _ _)⟩
  refine ⟨e, w, fun _ => rfl, rfl, _, pi_mv' (clc_mem_profiniteFundamentalGroup γ rfl (Subtype.ext (by
    change (tb ι _ (ι y.1) (ε * unitCirclePoint₂ 1)).2 = (tb ι _ (ι y.1) (ε * unitCirclePoint₂ 0)).2
    rw [circle_param_zero₂, circle_param_one₂]))) hπ, ?_, _, ε, _, ε0, tube, ⟨e.comp γ, e.comp γ, fun s => ⟨rfl, rfl⟩, profinitePathMap e π,
    ew ▸ P.map e hπ, rfl, rfl⟩, by simp [profinitePathMap_clc_eq_clc_comp]⟩
  rw [map_mul, map_mul, map_inv]
  refine isT_mv' ?_ (P.map _ hπ)
  rw [inc, profinitePathMap_comp, profinitePathMap_clc_eq_clc_comp]
  rcases o with _ | g
  · refine isT_out ((lineToConf _).comp γ) (kC D y ι).1 (ε : ℂ)⁻¹ (fun _ _ => rfl) (fun s => mul_inv _ _) fun i => ?_
    by_contra h
    rw [not_lt, norm_inv, Complex.norm_real, Real.norm_of_nonneg ε0.le] at h
    have p := (inv_pos.2 ε0).trans_le h
    exact tu _ (inv_ne_zero (norm_pos_iff.1 p)) (by rw [norm_inv]; exact inv_le_of_inv_le₀ ε0 h)
      ⟨i, (inv_inv _).symm⟩
  · refine isT_in _ ((lineToConf _).comp γ) (kC D y ι).1 ε (fun _ _ => rfl)
      (fun s => congrArg (· + _) (eval₂_at_apply ι y.1)) fun i hi => ?_
    by_contra h
    rw [not_lt, Complex.norm_real, Real.norm_of_nonneg ε0.le] at h
    refine tu _ (sub_ne_zero.2 ((kC D y ι).2.ne hi)) h ⟨i, ?_⟩
    change _ = eval₂ ι (ι y.1) g.1 + (_ - ι (eval y.1 g.1))
    rw [eval₂_at_apply]; ring
end
theorem km (l : BaseFacts) (hme : MeridianConjugacyClass) : AssemblyAuxiliarySecond := by
  intro m B K L _ _ _ s D y a a' typ g hg
  obtain ⟨o, rfl⟩ : ∃ o : Option D.Gr, g = o.map Subtype.val := by
    cases g; exacts [⟨none, rfl⟩, ⟨some ⟨_, hg⟩, rfl⟩]
  obtain ⟨e, w, he, hw, z, hz, tz, mz⟩ := line l typ a o
  obtain ⟨e', w', he', hw', z', hz', tz', mz'⟩ := line l typ a' o
  have v : ∀ (ι : K →+* ℂ) (w : PuncturedLine (kC D y ι)), w.1 = ι y.2 →
      (lineToConf _ w).1 = fun i => ι (i.elim y.2 Subtype.val) := fun ι w h => by ext (_ | i); exacts [h, rfl]
  let t : Option (kV D y) ↪ K := ⟨fun i => i.elim y.2 Subtype.val, fun i j h =>
    (lineToConf _ w).2 (by rw [v _ w hw]; exact congrArg s.i h)⟩
  obtain ⟨c, hc, ec⟩ := s.pre.cl _ t
  rw [show pt s.i t = inc _ w from congrArg mk (Subtype.ext (v _ w hw).symm)] at hc ec
  rw [show pt s.σ t = inc _ w' from congrArg mk (Subtype.ext (v _ w' hw').symm)] at hc
  obtain ⟨c1, hc1, e1⟩ := s.sys.tw _ _ _ _ tz
  obtain ⟨c2, hc2, e2⟩ := ((l.p3.cu _ _ none _ (by cases o <;> simp)).1 _ tz').2.1 _
    (isT_mv (isT_mv tz (mem_Pi.1 hc1)) hc)
  rw [← kr_some_eq_pu_none l] at hc2
  obtain ⟨c0, hc0, rfl⟩ := (l.b.ex _ _ w' w').surjOn ⟨mem_Pi.1 hc2.1, hc2.2⟩
  have m0 := pi_mv hz' hc0
  have E0 : s.E _ (profinitePathMap (inc _) z) = profinitePathMap (inc _) (lp (c0 * z' * c0⁻¹) m) := by
    rw [ec _ (isT_mem tz), e1, ← lp_conj₃ l, ← lp_conj₃ l, e2, lp_map l, map_mul, map_mul, map_inv]
  have k : ∀ {I : Type} [Finite I] {g : I → SurfaceForm₂ K} {φ φ'}, Rep φ (fun (z : FormSurface s.i D.SurfaceFormSet) i => fv s.i (g i) z.1) →
      Rep φ' (fun (z : FormSurface s.σ D.SurfaceFormSet) i => fv s.σ (g i) z.1) →
      s.E I (profinitePathMap φ (profinitePathMap e z)) = profinitePathMap φ' (profinitePathMap e' (lp (c0 * z' * c0⁻¹) m)) := by
    intro I _ g φ φ' r r'
    rw [← profinitePathMap_comp, ← profinitePathMap_comp]
    refine s.qd _ I _ (fun i => C ((g i).1 * y.1 + (g i).2.1) * X + C ((g i).2.2.eval y.1))
      (fun i => natDegree_linear_le.trans s.hd.1) _ _ (fun p => ?_) (fun p => ?_) y.2 y.2 w w w' w' hw hw hw' hw'
      z (mem_Pi.1 hz) _ (mem_Pi.1 (lp_mem l (Subgroup.isClosed_topologicalClosure _) m0 m)) E0
    · obtain ⟨c, hc, ec⟩ := r (e p)
      exact ⟨c, by rw [hc]; ext i; simp only [he, fv, eval₂_at_apply, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
        map_add s.i, map_mul s.i], ec⟩
    · obtain ⟨c, hc, ec⟩ := r' (e' p)
      exact ⟨c, by rw [hc]; ext i; simp only [he', fv, eval₂_at_apply, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
        map_add s.σ, map_mul s.σ], ec⟩
  have ew : e' w' = a'.b := Subtype.ext (by rw [he', hw', a'.hb])
  refine ⟨_, a'.Φ (profinitePathMap e' (c0 * z' * c0⁻¹)), mz, (((one hme s s.σ D y a' typ _ hg).2 _ mz').2.2.1 _).2
    ⟨a'.Φ (profinitePathMap e' c0), ⟨_, ew ▸ pi_map e' (mem_Pi.2 hc0), rfl⟩, by simp⟩, ?_⟩
  rw [← lp_map l, ← lp_map l]
  exact Prod.ext (k a.rep.1 a'.rep.1) (Prod.ext (k a.rep.2.1 a'.rep.2.1) (k a.rep.2.2 a'.rep.2.2))
end PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
