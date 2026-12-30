import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.CornerClass
import Gln.GaussianModel.ArthurParameters.Tower.Matching.ArcCount
import Gln.GaussianModel.Ramanujan.Averaging.LiftClasses

namespace ArthurParameters.Tower

open RamanujanBound CategoryTheory Variety Average Spectator GrMod Match

noncomputable section

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ} {𝒞 : Colours Ω}
  [𝒞.Invariant Γ] {r : ℕ}

theorem Match.onRoots_chart {K A : Type} [Field K] [Algebra k K] [Fintype A] {C D : LenCat K} {M : Mean A C D} {X : Variety k} [IsNoetherianRing X.A]
    {f : Variety.Map X P} {Q} {c : A → π.ColChart 𝒞 f C} (h) {l} {q : Polynomial K} (on : OnRoots l q (M.sheaf fun a => (c a).M)) : OnRoots l q (M.chart Q c h).M := on

theorem Match.onRoots_lifted {K : Type} [Field K] [Algebra k K] [P.Integral] {C : LenCat K} {B : P.Params} {R : Roots B} (l : Lifted C R π 𝒞) {q}
    (G : Average.Graph (horizontal B π.I) q) (Q i) : OnRoots (R.lines q i) (.X - .C (l.a i)) (l.chart G Q).M := (l.onFibre_sec Q).onRoots G i

theorem Match.exists_corner {K : Type} [Field K] [Algebra k K] {D : LenCat K} {X : Variety k} [X.Projective] {𝔏 ℜ : (base k r).Alg} {O : π.Operators 𝒞}
    {f : Variety.Map X P} {Z h} {bound : X.PoleBound Z h} {ε} {σ : Z → X.Form} {l : _ → _} (Ψ : Spectator.Sheaf 𝔏 ⥤ X.Sheaf D) [Ψ.Additive]
    (α : ∀ N, O.toAlg.Action f (Ψ.obj N)) (resp : ∀ {M N} u, Respects (α M) (α N) (Ψ.map u)) (smul : ∀ N (c : k), Ψ.map (c • 𝟙 N) = algebraMap k K c • 𝟙 _)
    (scalar : ∀ N, Scalar K (Ψ.obj N))
    (exact : ∀ {L M N} {u : L ⟶ M} {v : M ⟶ N}, Sheaf.LeftExact .univ u v → Mono (Ψ.map u) ∧ Lift.Exact (Ψ.map u) (Ψ.map v))
    (saturated : ∀ N, X.SaturatedOn Z (Ψ.obj N).el)
    (split : ∀ {L M N} {u : L ⟶ M} {v : M ⟶ N} (w) (e : Enlargement D), Sheaf.Short .univ u v → HasSection (modMap e.F (Ψ.map v)).hom (σ w).val)
    (off : ∀ w, f.pt w ∈ π.Z → w ∉ Z → ∃ s : X.Form, s.val ∈ w.ideal ∧ ∀ z ∈ Z, s.val ∉ z.ideal)
    (poles : ∀ N (e : Enlargement D), bound.Holds ε ((Ψ.obj N).mod e.F)) (cls : ∀ N, O.HasClass (α N) (l N)) {s} {L : Fin s → _} {S j₀ M η ρ T}
    {N : GrMod ℜ.deg (Spectator.Sheaf 𝔏)} (cube : ∀ [(modules Ψ α resp).Additive], ∃ Y, IsCube L S j₀ M η ρ T Y ∧ Nonempty (Y.obj .corner ≅ N.map (modules Ψ α resp))) :
    ∃ (D : LenCat K) (Φ : Corner 𝔏 O f bound ε σ l D) (Y : _) (T : _), IsCube L S j₀ M η ρ T Y ∧ Nonempty (Y.obj .corner ≅ N.map Φ.Φ) := by
  have : (modules Ψ α resp).Additive := ⟨GrMod.hom_ext (GrMod.congr_app Ψ.map_add :)⟩
  obtain ⟨Y, cube⟩ := cube
  refine ⟨D, {
    Φ := modules Ψ α resp
    scalar N c g := (GrMod.congr_app (smul N c) g).trans ((scalar N g c).symm.trans
      (((α N).comap.act_algebraMap _).symm.trans (congrArg _ (IsScalarTower.algebraMap_apply ..).symm)))
    exact h := (leftExact_iff.1 (exact h) :)
    saturated N := (congrArg (fun M : X.Sheaf D => X.SaturatedOn .univ M.el) (under_module (α N))).mpr ((saturated N).mono (Set.subset_univ _))
    split {_ M N _ v} w e h := HasSection.homDeg ?_
    inverts w a b := (off w a b).imp fun s => .imp_right fun o N a b e => (congrArg IsIso ((α N).comap.act_algebraMap _)).mpr
      (Stage.isIso_act (by simpa [← e] using s.mem) (Stage.bijective_smul (saturated N) s fun z m i => (o z m i).elim))
    poles N e := (congrArg (fun M : X.Sheaf D => bound.Holds ε (M.mod e.F)) (under_module (α N))).mpr (poles N e)
    cls }, Y, T, cube⟩
  have same {M N M' N' : X.Sheaf D} (a : M = M') (b : N = N') {u : M ⟶ N} {v : M' ⟶ N'} (q : u.app ≍ v.app) {c} (h : HasSection (modMap e.F v).hom c) :
      HasSection (modMap e.F u).hom c := by subst a b; rwa [show u = v from Hom.ext (eq_of_heq q)]
  exact same (under_module (α M)) (under_module (α N)) (v := Ψ.map v) .rfl (split w e h)

variable [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] [P.Integral] [𝒞.FiniteEntropy Γ] {𝔽 : Fld p} [IsHard 𝔽.L] (Λ : π.Laminates 𝒞 𝔽)
  {B : P.Params} [B.Good π.I] (R : Roots B) [Symmetric R] (F : P.Frames p π.I) (𝔏 ℜ : (base k r).Alg)

theorem matches' (sm : P.SmoothAlong π.I) (nonneg : ∀ j < (0 : ℤ), ℜ.deg j = ⊥) (β : B.generic.CMBound) (b : ℕ) (d : P.Point → P.Mod → ℝ) :
    Matches R 𝔏 ℜ (Λ.operators p sm Λ.c_ne) 𝔽 F nonneg β b d := by
  classical
  obtain ⟨q, H, pol, poles⟩ := have := Params.Good.integral (B := B) π.I; R.exists_poleBound p sm isGeneric (Params.Good.weakLef (B := B))
  refine ⟨q, H, pol, fun ε pos m ne => ?_⟩
  obtain ⟨G, poles⟩ := poles ε pos
  obtain ⟨bound, poles⟩ := poles m ne β (fun i => ⟨_, _, Average.Corner.frame_mem F i⟩) (fun _ => F.a) fun x z => Average.Corner.frame_covers F x z.1
  choose σ out split using fun z : (R.toBase q).pt ⁻¹' horizontal B π.I => exists_splitting 𝔏 𝒞 R β b d G F z.2
  refine ⟨bound, σ, out, fun S j₀ l m s => ?_⟩
  choose size small using exists_len_le (π := π) (𝒞 := 𝒞) β fun x V => (b + 1) * s * |d x V|
  obtain ⟨M, big⟩ := (S.finite_toSet.image fun g => Fintype.card F.ι * size (R.δ G (g + (R.toBase q).deg F.a))).bddAbove
  refine ⟨M, fun η pos => ?_⟩
  let before (ρ : Fin R.s → ℕ) (i : ℕ) := ∑ j : Fin R.s with j.1 < i, (ρ j + ρ j)
  choose θ pos le using fun i => exists_pos_mul_lt (pos i) (Fintype.card F.ι + Fintype.card F.ι ^ 2)
  obtain ⟨Q, ρ, n, edges⟩ := exists_parts 𝔏 ℜ 𝒞 R β b d G 𝔽 (S.image (· + (R.toBase q).deg F.a) ∪ S.image (· + (R.toBase q).deg (F.a + F.a + F.a))) j₀ l m s
    (fun i ρ => θ (before ρ i)) (fun _ _ => pos _) fun i ρ ρ' e => congrArg θ (Finset.sum_congr rfl fun j h => by rw [e j (Finset.mem_filter.1 h).2])
  refine ⟨before ρ, n, fun {K _ _ C} hC t inj N w hw hN W c lifts => ?_⟩
  choose L arc cls using lifts
  obtain ⟨D, A, V, hV, src, tgt, hD, onV, near⟩ := edges hC t W L hw arc
  let E := parts G A.mean L (jetSheaf W) hV src tgt
  have lies (N) := (lies_corners (A.mean fun _ => true) L G N).theta F (Λ.scale hD) (R.toBase q)
  have on (c : Average.Corner R.s) (i : Fin R.s) {E : (Fin R.s → Fin n) → (R.stage q).Sheaf C}
      (h : ∀ a, OnRoots (K := K) (R.lines q i) (Polynomial.X - Polynomial.C ((L a).a i)) (E a)) :
      OnRoots (K := K) (R.lines q i) (∏ t ∈ (A.A i (c i)).map ⟨t i, inj i⟩, (Polynomial.X - Polynomial.C t)) ((A.mean c).sheaf E) :=
    (A.mean c).onRoots (E := E) (l := R.lines q i) (t := fun a => (L a).a i) h fun a z => by rw [Finset.prod_map, arc]; exact eval_prod_eq_zero (t i) (A.mem c a z i)
  refine exists_corner (O := Λ.operators p sm Λ.c_ne) (E.Φ (fun _ => true) ⋙ F.theta (R.toBase q) (Λ.scale hD)) (fun N => Λ.action hD (E.atlas _ N) F)
    (fun u => Λ.action_map hD F (E.isHom _ u)) (fun N c => ?_) (fun N => scalar_theta F _ _ (E.scalar _ N))
    (fun h => leftExact_map (E.exact _ h) (F.theta (R.toBase q) (Λ.scale hD))) (lies · |>.saturated) (fun z e => split z _ L (Λ.scale hD) e.F e.additive e.leftExact e.rightExact) (fun z h n => ?_)
    (fun N e => have := e.additive; have := e.leftExact; have := e.rightExact
      poles _ (lies N) (fun i => summand_corner F _ (l := arcs L N) (fun a => (L a).generic N) (.refl _) i _) e.F) (fun N => ?_)
    (T := fun i σ => (A.A i σ).map ⟨t i, inj i⟩) fun {_} => ?_
  · have := (F.theta (R.toBase q) (Λ.scale hD)).congr_map (E.smul (fun _ => true) N c)
    rwa [(F.theta (R.toBase q) (Λ.scale hD)).map_smul, CategoryTheory.Functor.map_id] at this
  · obtain ⟨s, m, o⟩ := Average.Corner.exists_vertical (B := B) fun H => n ⟨h, H⟩
    exact ⟨(R.toBase q).form s, ((R.toBase q).mem_pt s.mem).1 m, fun z h m => o _ h.2 (((R.toBase q).mem_pt s.mem).2 m)⟩
  · refine (congrArg _ ?_).mp (hasClass_corner (A.mean fun _ => true) (l := arcs L N) G (fun a => (L a).generic N) Λ hD F sm)
    ext x V A
    refine ite_congr rfl (fun ⟨z, o⟩ => congrArg (Filter.limUnder _) (funext fun n => ?_)) fun _ => rfl
    simp only [Finset.sum_apply, Pi.smul_apply, cls _ N x z _ (Average.Corner.over_tensor o (F.dual n).G), ← Finset.sum_smul, Mean.sum_eq, one_smul]
  refine E.exists_cube (𝒜 := (Λ.operators p sm Λ.c_ne).toAlg) nonneg (F.theta (R.toBase q) (Λ.scale hD)) (Λ.action hD · F) (Λ.action_map hD F)
    (scalar_theta F _ _) (F.saturated_theta _ _) (·.theta F _ _) (fun j hj g h => ?_) (fun i => (Finset.disjoint_map _).2 (A.disjoint i)) (fun j i h => ?_)
    (fun c i N => on c i fun a => (arcs L N a).onFibre.onRoots G i) (fun c i g => onRoots_chart (Q := Q) (c := fun a => (arcs L (jetSheaf W g) a).chart G Q) (fun _ => rfl)
      (on c i fun a => onRoots_lifted (arcs L (jetSheaf W g) a) G Q i))
    (fun e g i n => by rw [Finset.prod_map]; exact onV e g i n) (fun j hj g h i _ _ u H => ?_)
    fun e x ne _ _ => (((lies_corners _ L G _).of_iso e).theta F (Λ.scale hD) (R.toBase q)).isIso_lines x ne
  · have : (N.twist j).size b / w ≤ (b + 1) * s := by
      rw [div_le_iff₀ hw, mul_assoc]
      exact size_twist_le (fun i m => le_trans (Finset.single_le_sum (f := fun i : ℕ => (Module.finrank k (N.mod.deg (i : ℤ)) : ℝ)) (by simp)
        (Finset.mem_range_succ_iff.2 m)) hN) hj
    refine (F.len_theta ..).trans (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (big ⟨g, h, rfl⟩))
    refine (Mean.len_obj ..).trans_le ((Link.Avg.ofMean _).sum_le fun a => small _ ((L a).col _) ((L a).generic _) fun x z V o A => ?_)
    refine ((L a).dense _ x z V o A).trans (mul_le_mul_of_nonneg_right ?_ (by simp))
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by unfold Sheaf.size; positivity)).trans (mul_le_mul_of_nonneg_right this (abs_nonneg _))
  · rw [Finset.card_map, Finset.card_map]
    exact (add_le_add (A.card_le ..) (A.card_le ..)).trans (Finset.single_le_sum (f := fun j => ρ j + ρ j) (by simp) (by simpa))
  · refine (F.isoError_theta ..).trans (le_trans ?_ (le _).le)
    rw [add_mul]
    gcongr <;> refine H _ _ (near j hj _ ?_ i)
    exacts [Finset.mem_union_left _ (Finset.mem_image_of_mem _ h), Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)]

end

end ArthurParameters.Tower
