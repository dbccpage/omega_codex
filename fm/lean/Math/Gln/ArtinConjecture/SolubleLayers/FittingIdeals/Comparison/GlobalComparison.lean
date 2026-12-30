import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.ResidualModelExistence
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.Sections

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function Lines IsLocalRing Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} (V : Small X) {B B' : D.Layer} {Q Q' : Finset D.Probe}
  [X.Principal] (S : Type) [CommRing S] [Algebra (Iwasawa X.Λ D.Γ) S] {f : Fin 5 → Iwasawa X.Λ D.Γ}

theorem Small.mem_galSpace {y : D.Pt X.toSliceRing} (h : B.Sufficient y Q') (hQ : Q' ⊆ Q) {Z} (v) :
    v ∈ B.selmerBundle X.toSliceRing Q' y.asIdeal.ResidueField Z ↔ v ∈ ((V.res B).base y.asIdeal.ResidueField).lineSpace V.R (pPlaces p) Z
      (fun i => B.marked (incl B hQ i).1 (incl B hQ i).2) fun i => algebraMap V.R _ ∘ V.ρ (B.lift (incl B hQ i).2)⁻¹ 0 := by
  have H := V.isPt h hQ
  have e : (D.VΓ X.toSliceRing).base y.asIdeal.ResidueField = V.ρ.base _ := by
    rw [← V.base_eq]
    exact MonoidHom.ext fun g => Matrix.ext fun i j => (IsScalarTower.algebraMap_apply V.R (Iwasawa X.Λbar D.Γ) y.asIdeal.ResidueField (V.ρ g i j)).symm
  rw [Layer.selmerBundle, e]
  refine exists_congr fun c => and_congr_left' (and_congr_left' ?_)
  exact ((H.lined (le_side B false)).rep.mono Set.subset_union_left).isContCocycle_extend (Iwasawa X.Λbar D.Γ)
    (M := y.asIdeal.ResidueField) (h := c)
    ((isLevel_pPlaces _).1.union (isPrimeSet_primes _ fun w : B.Places Q' => B.marked w.1 w.2))

section Face
open ArtinSoluble.Cech Glue Bundle

variable {j : Relabel D} {Z : Set (Place p)} {a : Dat X f} {I0 I M : Type} [Fintype I0]
  (G : V.G B Q Z I0 I) [AddCommGroup M] [Module S M] [Module (Iwasawa X.Λ D.Γ) M]
  [IsScalarTower (Iwasawa X.Λ D.Γ) S M]

variable (j M) in
structure OnModule (W : Bundle (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) D.Probe D.GK) (N : Subgroup D.GK) (hQ : Q' ⊆ Q) : Prop where
  image : ∀ v, W.IsAdicSection N Q' v ↔ ∃ x ∈ (V.mat3 S G.T).pre (Sum.elim (fun _ => False) fun w => w.1.1 ∈ Q') M,
    j.un (mvec ((G.C (incl B hQ)).map (V.lift S)) x) = v
  inj : ∀ x : I0 → M, mvec (V.mat3 S G.T).D0 x = 0 → x = 0
  ker : ∀ x ∈ (V.mat3 S G.T).pre (Sum.elim (fun _ => False) fun w => w.1.1 ∈ Q') M,
    mvec ((G.C (incl B hQ)).map (V.lift S)) x = 0 ↔ ∃ y, mvec (V.mat3 S G.T).D0 y = x
  onto : ∀ y : _ → M, ∃ x, ∀ k, ¬ Sum.elim (fun _ => False) (fun w : B.Places Q => w.1.1 ∈ Q') k →
    mvec (V.mat3 S G.T).D1 x k = y k

theorem onModule (h : Fits j Z B Q a) (F : Face) (hM : Lives (algebraMap X.Λ (Iwasawa X.Λ D.Γ) X.u) 1 (mon f F) M) :
    OnModule V S j M G a.W a.N (h.sub F) := by
  classical
  have k : ∀ x : M, uS X S • x = 0 := fun x => by rw [algebraMap_smul, ← hM.1 x, pow_one]
  let := modBar k
  let := V.mod k
  have := V.tower k
  have hA : ∀ a (x : M), (X.reduction D.Γ).π a • x = a • x := fun a x => (liftBar_smul k a x).trans (algebraMap_smul S a x)
  have bij : ∀ t ∈ (mon f F).map (X.reduction D.Γ).π, Bijective fun x : M => t • x := by
    rintro _ ⟨t, ht, rfl⟩; simpa only [hA] using hM.2 t ht
  have red := fun (y : D.Pt X.toSliceRing) (hy : (mon f F).map (X.reduction D.Γ).π ≤ y.asIdeal.primeCompl) =>
    h.red F y fun t ht => hy ⟨t, ht, rfl⟩
  have pt := fun y hy => V.isPt (red y hy) (h.sub F)
  have pre : ∀ x, x ∈ (V.mat3 S G.T).pre (Sum.elim (fun _ => False) fun w => w.1.1 ∈ a.faceIndexUnion F) M ↔
      mvec (G.T.QuotientDifferential fun w => w.1.1 ∈ a.faceIndexUnion F) x = 0 := fun x =>
    ⟨fun e => funext (Sum.rec (fun k => e (.inl k) id) fun k => e (.inr k) k.2),
      fun e => Sum.rec (fun k _ => congrFun e (.inl k)) fun k hk => congrFun e (.inr ⟨k, hk⟩)⟩
  have h0 := fun (M : Type) [AddCommGroup M] [Module V.R M] (x : I0 → M) =>
    mv_fromRows_eq_zero.2 ⟨G.T.mulVec_Dq_mulVec_D0 (fun w => w.1.1 ∈ a.faceIndexUnion F) x, G.C_D0 (σ := incl B (h.sub F)) x⟩
  have ex := fun y hy x e => (mv_fromRows_eq_zero.1 e).elim (G.pt_exact (pt y hy) (x := x))
  refine ⟨fun v => ?_, inj_of_points (D := G.T.D0) bij fun y hy => G.pt_inj (pt y hy), fun x hx => ?_, fun y => ?_⟩
  · simp only [isAdicSection_iff_mem_of_pow_smul_zero hM.1, h.N, pre]
    exact mem_iff_image (X.reduction D.Γ) hA a.W j bij _ _ _ h0 ex (d := Empty) 0 (fun _ => zero_mv _) (fun y hy x _ => G.pt_surj (pt y hy) x)
      (fun hy y => (h.gauss (red ⊥ hy) y).trans ((V.mem_galSpace (red ⊥ hy) (h.sub F) _).trans (G.mem_lineSpace (pt ⊥ hy)))) v
  · exact ⟨fun e => exact_of_points bij (h0 _) ex x (mv_fromRows_eq_zero.2 ⟨(pre x).1 hx, e⟩),
      fun ⟨y, e⟩ => e ▸ G.C_D0 (σ := incl B (h.sub F)) y⟩
  · obtain ⟨x, e⟩ := surj_of_points bij (fun y hy => G.pt_surj (pt y hy)) (y ∘ Sum.map id Subtype.val)
    exact ⟨x, Sum.rec (fun k _ => congrFun e (.inl k)) fun k hk => congrFun e (.inr ⟨k, hk⟩)⟩

variable {V S G} in
def OnModule.c1 {W N} {hQ : Q' ⊆ Q} (h : OnModule V S j M G W N hQ) :
    (V.mat3 S G.T).pre (Sum.elim (fun _ => False) fun w => w.1.1 ∈ Q') M →ₗ[S] W.completeSections S N Q' M :=
  (j.jInverseLinear B Q' M S ∘ₗ matVecLin M ((G.C (incl B hQ)).map (V.lift S))).restrict fun x hx => (h.image _).2 ⟨x, hx, rfl⟩

variable (j M) in
def stdTwo (m : Type) {N} (hN : N = B.sub) (hQ : Q' ⊆ Q) :
    supp S (Sum.elim (fun _ : m => False) fun w : B.Places Q => w.1.1 ∈ Q') M →ₗ[S] fn S N Q' M :=
  (j.jInverseLinearSummand B Q' M .inl S ∘ₗ LinearMap.funLeft S M fun w => Sum.inr (incl B hQ w)).restrict
    fun _ _ => hN ▸ j.isFn_un₁ _ _

theorem fn_stdTwo {m : Type} {N} (hN : N = B.sub) (hQ : Q' ⊆ Q) (y) (w : B.Places Q) :
    j.sgn (.inl w.1.1) • (stdTwo S j M m hN hQ y).1 w.1.1 (j.pw (B.lift w.2) * j.shift (.inl w.1.1)) = y.1 (.inr w) := by
  by_cases hw : w.1.1 ∈ Q'
  · exact j.fn_un₁ .inl (fun w => y.1 (.inr (incl B hQ w))) (⟨_, hw⟩, w.2)
  · rw [IsFn.supp (stdTwo S j M m hN hQ y).2 _ hw, smul_zero, y.2 (.inr w) hw]

theorem stdTwo_bijective {m : Type} {N} (hN : N = B.sub) (hQ : Q' ⊆ Q) : Bijective (stdTwo S j M m hN hQ) := by
  refine ⟨fun x y e => Subtype.ext (funext ?_), fun v => ?_⟩
  · rintro (k | w)
    · rw [x.2 (.inl k) id, y.2 (.inl k) id]
    · rw [← fn_stdTwo (j := j) S hN hQ x, e, fn_stdTwo]
  subst hN
  refine ⟨⟨Sum.elim 0 fun w => j.sgn (.inl w.1.1) • v.1 w.1.1 (j.pw (B.lift w.2) * j.shift (.inl w.1.1)), ?_⟩,
    Subtype.ext (j.un₁_fn .inl v.2)⟩
  rintro (k | w) hw
  · rfl
  · rw [Sum.elim_inr, IsFn.supp v.2 _ hw, smul_zero]

theorem un₁_agree {Q₁ Q₂ : Finset D.Probe} (h : Q₁ ⊆ Q₂) (h₂ : Q₂ ⊆ Q) {M' : Type} [AddCommGroup M'] [Module S M']
    (φ : M →ₗ[S] M') (i) (y : B.Places Q → M) (y' : B.Places Q → M') (e : ∀ w, y' w = φ (y w)) (q g)
    (z : q ∈ Q₁ ∨ ∀ w : B.Places Q, w.1.1 ∉ Q₁ → y w = 0) :
    j.un₁ i (y' ∘ incl B h₂) q g = φ (j.un₁ i (y ∘ incl B (h.trans h₂)) q (1⁻¹ * g)) := by
  by_cases a : q ∈ Q₁
  · simp [Relabel.un₁, a, h a, e, Units.smul_def, incl]
  · rw [Relabel.un₁, Relabel.un₁, dif_neg a, map_zero]
    exact dite_eq_right_iff.2 fun _ => by rw [Function.comp_apply, e, z.resolve_left a _ a, map_zero, smul_zero]

end Face

open ArtinSoluble.Cech Glue in
theorem nonempty_std {j : Relabel D} {Z} {a : Dat X f} (h : Fits j Z B Q a) {I0 I : Type} [Fintype I0]
    (G : V.G B Q Z I0 I) : Nonempty (Std V S j G a) := by
  have H := fun F => onModule V S (M := OnFace (uS X S) (algebraMap _ S ∘ f) F) G h F (Loc.lives kill_bar)
  have row : ∀ {M : Type} [AddCommGroup M] [Module S M] (x : _ → M) w,
      mvec ((G.C id).map (V.lift S)) x (.inl w) = mvec (V.mat3 S G.T).D1 x (.inr w) := fun x w => by
    simp only [GlobalStrictModel.C, ← G.τ_eq, Small.mat3_D1, FunctorComplex.D1, FunctorComplex.S, G.ℓ_eq]; rfl
  refine ⟨⟨⟨?_, fun F => (H F).c1, fun F => stdTwo S j _ _ h.N (h.sub F), ?_, 
    fun F x => Subtype.ext (congrArg (j.un₁ .inl) (funext fun w => row x.1 (incl B (h.sub F) w))), ?_, ?_, fun F => (H F).inj,
    fun F x => ?_, fun F v => ?_, fun F => stdTwo_bijective S h.N (h.sub F), fun F => (H F).onto⟩, h.N, h.sub,
    fun F x => j.fn_inverse _, fun F => fn_stdTwo S h.N (h.sub F)⟩⟩
  · rintro F F' l (k | w) e
    exacts [e, probes_subset_of_le le_rfl l e]
  · rintro F (_ | _ | _ | n) h1 h2
    exacts [inferInstanceAs (Subsingleton PUnit), (h1 rfl).elim, (h2 rfl).elim, inferInstanceAs (Subsingleton PUnit)]
  · intro F F' l x x' e
    have e := congrFun ((congrArg (mvec ((G.C id).map (V.lift S))) (funext e)).trans (mulVec_comp₂ _ _ _))
    refine Subtype.ext (secMap_eq (le_refl a) l 1 _ ((Coeff.bar _ f S).lives F') ((H F).c1 x) ((H F').c1 x').2 ⟨fun q g => ?_, fun q hq g => ?_⟩)
    · exact un₁_agree S (probes_subset_of_le le_rfl l) (h.sub F') _ .inl _ _ (fun w => e (.inl w)) q g
        (.inr fun w hw => (row x.1 w).trans (x.2 (.inr w) hw))
    · exact un₁_agree S (probes_subset_of_le le_rfl l) (h.sub F') _ .inr _ _ (fun w => e (.inr w)) q g (.inl hq)
  · intro F F' l x x' e
    exact Subtype.ext (funext₂ fun q g => (un₁_agree S (probes_subset_of_le le_rfl l) (h.sub F') _ .inl _ _
      (fun w => e (.inr w)) q g (.inr fun w => x.2 (.inr w))).symm)
  · exact Subtype.ext_iff.trans ((map_eq_zero_iff (j.jInverseLinear B _ _ S) j.inverse_injective).trans ((H F).ker x.1 x.2))
  · obtain ⟨x, x1, x2⟩ := ((H F).image _).1 v.2
    exact ⟨⟨x, x1⟩, Subtype.ext x2⟩

end ArtinSoluble.R.ModelComparison₂
