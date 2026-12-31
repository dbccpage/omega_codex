import Gln.GaussianModel.Cohomology.GenericFibre.FreeResolution
import Gln.GaussianModel.Cohomology.GenericFibre.Growth

noncomputable section
namespace GaussianCohomology.Extend
open RamanujanBound Variety GaussianFoundations.Laurent CategoryTheory Limits Function Filter Topology Cut TensorProduct CochainComplex

theorem exists_down {T : ℤ → Type*} (r : ∀ p, T p → T (p + 1) → Prop) (ne : ∀ p, Nonempty (T p)) (top : ∀ p ≥ 1, ∀ a b, r p a b) (step : ∀ p b, ∃ a, r p a b) :
    ∃ f : ∀ p, T p, ∀ p, r p (f p) (f (p + 1)) := by
  choose next h using step
  let F (n : ℕ) : ∀ p, T p := n.rec (fun p => (ne p).some) fun _ f p => next p (f _)
  refine ⟨fun p => F (1 - p).toNat p, fun p => (le_or_gt 1 p).elim (top p · _ _) fun l => ?_⟩
  simpa only [show (1 - p).toNat = (1 - (p + 1)).toNat + 1 by omega] using! h p _

section
variable {k : Type} [Field k] {X : Variety k} {R : Type} [OpField R] [Algebra k R] {L M N : ℕ → X.Rep R} {u v : ∀ s, M s ⟶ N s} {n : ℕ} {g : X.G}

def Tiny (u : ∀ s, M s ⟶ N s) : Prop := ∀ b, Tendsto (fun s => erank ((partF R b).map (u s))) atTop (𝓝 0)

theorem tendsto_zero_of_le {f g : ℕ → ENNReal} (h : Tendsto g atTop (𝓝 0)) (l : ∀ s, f s ≤ g s) : Tendsto f atTop (𝓝 0) := tendsto_nhds_bot_mono' h l

namespace Tiny

@[simp] theorem zero : Tiny fun s => (0 : M s ⟶ N s) := fun _ => by simp only [Functor.map_zero, imageLength_zero, tendsto_const_nhds]
theorem comp (h : Tiny u) (w : ∀ s, N s ⟶ L s) : Tiny fun s => u s ≫ w s := fun b => tendsto_zero_of_le (h b) fun _ => by
  rw [Functor.map_comp]; exact imageLength_comp_le_left ..
theorem after (h : Tiny u) (w : ∀ s, L s ⟶ M s) : Tiny fun s => w s ≫ u s := fun b => tendsto_zero_of_le (h b) fun _ => by
  rw [Functor.map_comp]; exact imageLength_comp_le_right ..
theorem add (h : Tiny u) (h' : Tiny v) : Tiny fun s => u s + v s := fun b => tendsto_zero_of_le (add_zero (0 : ENNReal) ▸ (h b).add (h' b)) fun _ => by
  rw [Functor.map_add]; exact imageLength_add_le ..
theorem sub (h : Tiny u) (h' : Tiny v) : Tiny fun s => u s - v s := by simpa [sub_eq_add_neg] using h.add (h'.comp fun _ => -𝟙 _)

theorem apply (h : Tiny u) {m : ∀ s, M s} (mem : ∀ s, m s ∈ (M s).deg g) : Tendsto (fun s => wt R (u s (m s))) atTop (𝓝 0) :=
  (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp <| tendsto_zero_of_le (h g) fun s =>
    (moduleLength_mono ((Submodule.span_singleton_le_iff_mem ..).2 (by exact ⟨_, ⟨⟨m s, mem s⟩, rfl⟩, rfl⟩))).trans
      (moduleLength_map_le (⟨⟨Rep.Part.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (N s).Part g →ₗ[R] N s) ((u s).part g).range)

theorem of_basis [X.Projective] (B : ∀ s, Based (M s) n g) {ε : Fin n → ℕ → ℝ} (t : ∀ a, Tendsto (ε a) atTop (𝓝 0))
    (l : ∀ a s, wt R (u s ((B s).v a)) ≤ ε a s) : Tiny u := fun b =>
  tendsto_zero_of_le (by simpa only [Finset.sum_const_zero, mul_zero, ENNReal.ofReal_zero] using
    (ENNReal.tendsto_ofReal ((tendsto_finsetSum .univ fun a _ => squeeze_zero (fun _ => wt_nonneg _) (l a) (t a)).const_mul _))) fun s => (B s).erank_le (u s) b

end Tiny

def NearIso (u : ∀ s, M s ⟶ N s) : Prop := ∃ v : ∀ s, N s ⟶ M s, (Tiny fun s => 𝟙 _ - u s ≫ v s) ∧ Tiny fun s => 𝟙 _ - v s ≫ u s

theorem NearIso.of_basis [X.Projective] (B : ∀ s, Based (M s) n g) (B' : ∀ s, Based (N s) n g) {y : Fin n → ℕ → R}
    (t : ∀ a, Tendsto (fun s => 1 - ‖y a s‖) atTop (𝓝 0)) (e : ∀ s a, u s ((B s).v a) = (N s).act (y a s) ((B' s).v a)) : NearIso u := by
  choose z reg using OpField.regular (R := R)
  choose v f using fun s => (B' s).exists_desc (fun a => (M s).act (z (y a s)) ((B s).v a)) fun a => (M s).act_mem _ ((B s).mem a)
  refine ⟨v, .of_basis B t fun a s => ?_, .of_basis B' t fun a s => ?_⟩
  · rw [← rank_mul_quasi (reg _), ← rank_one_sub (by rw [← mul_assoc, reg])]
    simpa [e, f, Variety.Rep.smul_def] using wt_smul_le_rank (1 - y a s * z (y a s)) ((B s).v a)
  · rw [← rank_quasi_mul (reg _), ← rank_one_sub (by rw [mul_assoc, ← mul_assoc (y a s), reg])]
    simpa [e, f, Variety.Rep.smul_def] using wt_smul_le_rank (1 - z (y a s) * y a s) ((B' s).v a)

open mappingCone in
theorem tiny_cone {K L : ℕ → CochainComplex (X.Rep R) ℤ} (f : ∀ s, K s ⟶ L s) (h : ∀ p, NearIso fun s => (f s).f p) (j : ℤ) (b : X.G) :
    Tendsto (fun s => moduleLength R (((mappingCone (f s)).homology j).Part b)) atTop (𝓝 0) := by
  choose χ l r using h
  let x s := (mappingCone (f s)).iCycles j ≫ (fst (f s)).1.v j (j + 1) rfl
  let y s := (mappingCone (f s)).iCycles j ≫ (snd (f s)).v j j (add_zero j)
  have t := ((((l (j + 1)).after fun s => x s + y s ≫ χ j s ≫ (K s).d j _).sub (((r j).after y).comp fun s => (L s).d j _ ≫ χ _ s)).comp
    fun s => (inl (f s)).v (j + 1) j (by omega)).add (((r j).after y).comp fun s => (inr (f s)).f j)
  refine tendsto_zero_of_le (t b) fun s => ?_
  let w := 𝟙 _ - y s ≫ χ j s ≫ (inl (f s)).v j (j - 1) (by omega) ≫ (mappingCone (f s)).toCycles _ j
  have z : x s ≫ (f s).f _ = -y s ≫ (L s).d j _ := by
    rw [eq_neg_iff_add_eq_zero, Category.assoc, Category.assoc, ← Preadditive.comp_add, ← d_snd_v, HomologicalComplex.iCycles_d_assoc, zero_comp]
  have := imageLength_comp_le_left ((partF R b).map w) ((partF R b).map ((mappingCone (f s)).homologyπ j))
  rw [← Functor.map_comp, show w ≫ _ = (mappingCone (f s)).homologyπ j by simp [w], imageLength_of_epi,
    ← imageLength_comp_mono _ ((partF R b).map ((mappingCone (f s)).iCycles j)), ← Functor.map_comp] at this
  refine this.trans_eq (congrArg (fun u => erank ((partF R b).map u)) ?_)
  have e : (mappingCone (f s)).iCycles j = x s ≫ (inl (f s)).v (j + 1) j (by omega) + y s ≫ (inr (f s)).f j := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, id_X, Category.comp_id]
  simp only [w, Preadditive.sub_comp, Category.assoc, HomologicalComplex.toCycles_i, inl_v_d (f s) j (j - 1) (j + 1) (by omega) (by omega), Category.id_comp]
  rw [e]
  clear_value w x y
  simp [reassoc_of% z]; abel

end

namespace Setting
variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Variety k} {Y : Variety K} {R R' : Type} [OpField R] [OpField R'] [Algebra k R] [Algebra k R']
  [Algebra K R'] [IsScalarTower k K R'] (S : Setting X Y R R') {M N : X.Rep R} {n m : ℕ} {g : X.G} {b : Y.G} {ε : ℝ}

theorem exists_based (B : Based M n g) (e : S.j.deg g = b) : ∃ B' : Based (S.gen.obj M) n b, ∀ a, B'.v a = (S.toGen M).lin (B.v a) := by
  subst e
  obtain ⟨f, e⟩ : ∃ f : X.A ⊗[k] (Fin n → R) →+ Y.A ⊗[K] (Fin n → R'), ∀ a r, f (a ⊗ₜ r) = S.j.ring a ⊗ₜ fun l => S.i (r l) :=
    ⟨liftAddHom (AddMonoidHom.mk' (fun a : X.A => AddMonoidHom.mk' (fun r : Fin n → R => S.j.ring a ⊗ₜ[K] fun l => S.i (r l)) (by simp [← tmul_add, Pi.add_def]))
      fun _ _ => AddMonoidHom.ext (by simp [add_tmul]))
      fun c a r => by
        simp only [AddMonoidHom.mk'_apply, Algebra.smul_def c a, map_mul, Map.Linear.commutes]
        rw [← Algebra.smul_def, smul_tmul]; simp [Pi.smul_def], fun _ _ => rfl⟩
  let F : Based _ n (S.j.deg g) := ⟨.refl (Y.freeOn R' _ _)⟩
  let φ : S.Over (X.freeOn R (Fin n → R) (-g)) (Y.freeOn R' (Fin n → R') (-S.j.deg g)) :=
    ⟨⟨f.toAddHom, fun a x => x.inductionOn (by simp [smul_tmul', e]) (by simp +contextual)⟩,
      fun r x => x.inductionOn (fun a v => (e a (r • v)).trans (by simp [e, Mod.actTimes_tmul Y.O, Pi.smul_def])) fun _ _ a b => by simp only [map_add, a, b],
      fun h => Mod.times_induction (M := X.O) h (fun a h r => Set.mem_of_eq_of_mem (e a r) (Mod.tmul_mem_times (M := Y.O) (by simpa using S.j.map_mem h) _))
        fun _ _ a b => by rw [map_add]; exact add_mem a b⟩
  obtain ⟨u, p⟩ := F.exists_desc _ fun a => (S.toGen M).mem (B.mem a)
  obtain ⟨v, q⟩ := (S.isGen M).exists_desc (φ.after B.iso.inv)
  have q a : v ((S.toGen M).lin (B.v a)) = F.v a := (q _).trans <| congr(f ($(B.iso.hom_inv_id) _)).trans <| (e ..).trans <|
    congrArg₂ _ (map_one _) (funext fun l => by simp [Pi.single_apply])
  refine ⟨⟨u, v, F.hom_ext fun a => congr(v $(p a)).trans (q a), (S.isGen M).hom_ext ((Variety.Rep.bijective_iso B.iso).2.forall.2 fun x => ?_)⟩, p⟩
  have r a : (v ≫ u) ((S.toGen M).lin (B.v a)) = _ := congr(u $(q a)).trans (p a)
  generalize v ≫ u = w at r
  exact x.inductionOn (fun _ _ => by rw [B.iso_tmul]; simp [r]) fun _ _ a b => by simp only [map_add, a, b]

theorem eventually_cycle (d : M ⟶ N) {v : S.gen.obj M} (h : v ∈ (S.gen.obj M).deg (S.j.deg g)) (l : wt R' (S.gen.map d v) < ε) :
    ∀ᶠ u : ℕ in atTop, ∃ (y : R') (m : M), IsUnit y ∧ m ∈ M.deg (g + u • S.x.deg) ∧ d m = 0 ∧ wt R' (v - y • (S.toGen M).lin m) < ε := by
  obtain ⟨y, m, u, z, l⟩ := S.exists_cycle d l
  let φ := (S.toGen M).after (Variety.Rep.fromKer d)
  filter_upwards [S.fibre.eventually_homog φ.lin φ.mem g ⟨m, z⟩] with _ ⟨w, mem, (e : (S.toGen M).lin w.1 = (S.gen.obj M).proj _ ((S.toGen M).lin m))⟩
  let π : S.gen.obj M →ₗ[R'] S.gen.obj M := ⟨((S.gen.obj M).proj (S.j.deg g)).toAddHom, fun r => Mod.proj_hom ((S.gen.obj M).op r) _⟩
  refine ⟨y, w.1, u, mem, w.2, lt_of_le_of_lt (le_of_eq_of_le (congrArg _ ?_) (wt_map_le π _)) l⟩
  rw [map_sub, map_smul, e]; exact congrArg (· - _) (Mod.proj_of_mem _ h).symm

structure Stage {F F' : Y.Rep R'} (d : F ⟶ F') (n : ℕ) (b : Y.G) where
  (L N : ℕ → X.Rep R)
  based (s) : ∃ g, S.j.deg g = b ∧ Nonempty (Based (L s) n g)
  D (s) : L s ⟶ N s
  ψ (s) : F ⟶ S.gen.obj (L s)
  e : ℕ → (F ⟶ F)
  c : ℕ → (F ⟶ F')
  near : NearIso ψ
  tiny_e : Tiny fun s => 𝟙 F - e s
  tiny_c : Tiny fun s => d - c s
  comm (s) : ∃ χ, ψ s ≫ S.gen.map (D s) = c s ≫ χ

variable [Y.Projective] {F₀ F F' : Y.Rep R'} {d : F ⟶ F'}

theorem nonempty_stage (B : Based F n b) : Nonempty (S.Stage d n b) := by
  obtain ⟨g, e⟩ := S.fibre.deg_surjective b
  obtain ⟨B', -⟩ := S.exists_based (n := n) ⟨.refl _⟩ e
  exact ⟨fun _ => _, fun _ => X.freeOn R R 0, fun _ => ⟨g, e, ⟨⟨.refl _⟩⟩⟩, 0, fun _ => B.iso.inv ≫ B'.iso.hom, fun _ => 𝟙 _, fun _ => d,
    ⟨fun _ => B'.iso.inv ≫ B.iso.hom, by simp, by simp⟩, by simp, by simp, fun _ => ⟨0, by simp⟩⟩

theorem exists_stage {n' b'} (A : S.Stage d n' b') (B : Based F₀ n b) (d₀ : F₀ ⟶ F) (dd : d₀ ≫ d = 0) [Module.Projective R' F] [Module.Projective R' F'] :
    ∃ C : S.Stage d₀ n b, ∀ s, ∃ D : C.L s ⟶ A.L s, (∀ m, C.D s m = 0 → D m = 0) ∧ D ≫ A.D s = 0 ∧ C.c s ≫ A.c s = 0 ∧
      C.ψ s ≫ S.gen.map D = C.c s ≫ A.ψ s ∧ C.e s ≫ d₀ = C.c s ≫ A.e s := by
  obtain ⟨g, rfl⟩ := S.fibre.deg_surjective b
  let z a := d₀ (B.v a)
  have hz a : z a ∈ F.deg _ := d₀.mod.map_mem (B.mem a)
  have t₁ a : Tendsto (fun s => wt R' (A.c s (z a))) atTop (𝓝 0) := by simpa [show d (z a) = 0 from congr($dd _)] using A.tiny_c.apply fun _ => hz a
  have t₂ a : Tendsto (fun s => wt R' (z a - A.e s (z a))) atTop (𝓝 0) := A.tiny_e.apply fun _ => hz a
  choose u y w unit mem cycle near using fun s : ℕ => (eventually_all.2 fun a => S.eventually_cycle (A.D s) ((A.ψ s).mod.map_mem (hz a))
    (ε := wt R' (A.c s (z a)) + 1 / (s + 1)) <| (A.comm s).elim fun χ e =>
      (congr(wt R' ($e (z a))).trans_le (wt_map_le χ.lin _)).trans_lt (lt_add_of_pos_right _ (by positivity))).exists
  have kill a s : ∃ e : R', e • A.c s (z a) = 0 ∧ e • (z a - A.e s (z a)) = 0 ∧ e • (A.ψ s (z a) - y s a • (S.toGen _).lin (w s a)) = 0 ∧
      ‖1 - e‖ ≤ wt R' (A.c s (z a)) + wt R' (z a - A.e s (z a)) + (wt R' (A.c s (z a)) + 1 / (s + 1)) := by
    have one {T : Type} [AddCommGroup T] [Module R' T] [Module.Projective R' T] (v : T) (e : R') : ∃ f, (f * e) • v = 0 ∧ ‖1 - f * e‖ ≤ ‖1 - e‖ + wt R' v := by
      obtain ⟨φ, q⟩ := exists_functional (R := R') (e • v)
      refine ⟨1 - φ (e • v), by rw [mul_smul, sub_smul, q]; simp, ?_⟩
      grw [one_sub_mul, ← sub_add, norm_add_le, rank_mul_le_left, ← wt_self (φ _), wt_map_le, wt_smul_le]
    obtain ⟨_, e, ⟨B⟩⟩ := A.based s
    have := (S.exists_based B e).choose.projective
    obtain ⟨e₁, p₁, l₁⟩ := one (A.c s (z a)) 1
    obtain ⟨e₂, p₂, l₂⟩ := one (z a - A.e s (z a)) (e₁ * 1)
    obtain ⟨e₃, p₃, l₃⟩ := one (A.ψ s (z a) - y s a • (S.toGen _).lin (w s a)) (e₂ * (e₁ * 1))
    rw [sub_self, norm_zero] at l₁
    exact ⟨_, by rw [mul_smul, mul_smul, p₁]; simp, by rw [mul_smul, p₂]; simp, p₃, by linarith [near s a]⟩
  choose r p₁ p₂ p₃ le using kill
  have t a : Tendsto (fun s => ‖1 - r a s‖) atTop (𝓝 0) := squeeze_zero (fun _ => norm_nonneg _) (le a)
    (by simpa only [add_zero] using ((t₁ a).add (t₂ a)).add ((t₁ a).add tendsto_one_div_add_atTop_nhds_zero_nat))
  obtain ⟨L, ⟨V⟩⟩ : ∃ L : ℕ → X.Rep R, Nonempty (∀ s, Based (L s) n (g + u s • S.x.deg)) := ⟨_, ⟨fun _ => ⟨.refl _⟩⟩⟩
  choose V' hV using fun s => S.exists_based (b := S.j.deg g) (V s) (by simp)
  choose D hD using fun s => (V s).exists_desc (w s) (mem s)
  choose e he using fun s => B.exists_desc _ fun a => F₀.act_mem (r a s) (B.mem a)
  choose ψ hψ using fun s => B.exists_desc _ fun a => (S.gen.obj (L s)).act_mem (r a s * y s a) ((V' s).mem a)
  have tiny : Tiny fun s => 𝟙 F₀ - e s := .of_basis (fun _ => B) t fun a s => by simpa [he, Variety.Rep.smul_def] using wt_smul_le_rank (1 - r a s) (B.v a)
  simp only [Variety.Rep.smul_def, map_sub, sub_eq_zero, z] at p₁ p₂ p₃
  have comm s : ψ s ≫ S.gen.map (D s) = (e s ≫ d₀) ≫ A.ψ s := B.hom_ext (by simp [hψ, he, hV, hD, p₃])
  exact ⟨⟨L, A.L, fun s => ⟨_, by simp, ⟨V s⟩⟩, D, ψ, e, fun s => e s ≫ d₀,
    .of_basis (fun _ => B) V' (fun a => squeeze_zero (fun _ => sub_nonneg.2 (Neumann.le_one _))
      (fun s => by simpa only [rank_mul_unit (unit s a), norm_one] using norm_sub_norm_le 1 (r a s)) (t a)) hψ,
    tiny, by simpa using tiny.comp fun _ => d₀, fun s => ⟨_, comm s⟩⟩,
    fun s => ⟨D s, fun _ => id, (V s).hom_ext (by simp [hD, cycle]), B.hom_ext (by simp [he, p₁]), comm s, B.hom_ext (by simp [he, ← p₂])⟩⟩

theorem exists_roof_of_nearIso {C : CochainComplex (Y.Rep R') ℤ} {n b} (h : IsFreeComplex C m n b) :
    ∃ (L : ℕ → CochainComplex (X.Rep R) ℤ) (C' : ℕ → CochainComplex (Y.Rep R') ℤ) (e : ∀ s, C' s ⟶ C) (ψ : ∀ s, C' s ⟶ (S.gen.mapHomologicalComplex _).obj (L s)),
      (∀ s, ∃ g, (∀ p, S.j.deg (g p) = b p) ∧ IsFreeComplex (L s) m n g) ∧ (∀ s, IsFreeComplex (C' s) m n b) ∧
        (∀ p, NearIso fun s => (e s).f p) ∧ ∀ p, NearIso fun s => (ψ s).f p := by
  have B p := (h.based p).some
  have (p : ℤ) := (B p).projective
  obtain ⟨A, r⟩ := exists_down (T := fun p => S.Stage (C.d p (p + 1)) (n p) (b p)) _ (fun p => S.nonempty_stage (B p)) (fun p l A _ => by
      intro s
      have z := (B p).isZero (h.zero (.inr l))
      obtain ⟨_, -, ⟨V⟩⟩ := A.based s
      exact ⟨0, fun _ _ => rfl, zero_comp, z.eq_of_src .., z.eq_of_src .., z.eq_of_src ..⟩)
    fun p A => S.exists_stage A (B p) (C.d p (p + 1)) (C.d_comp_d ..)
  choose D ker DD cc hψ he using r
  refine ⟨fun s => .of (fun p => (A p).L s) (D · s) fun p => Variety.Rep.hom_ext fun m => ker _ _ _ congr($(DD p s) m),
    fun s => .of C.X (fun p => (A p).c s) (cc · s), fun s => ⟨fun p => (A p).e s, by rintro p _ rfl; simpa using he p s⟩,
    fun s => ⟨fun p => (A p).ψ s, by rintro p _ rfl; simpa using hψ p s⟩, fun s => ?_, fun _ => ⟨h.based, h.zero⟩,
    fun p => ⟨fun _ => 𝟙 _, (A p).tiny_e, (A p).tiny_e⟩, fun p => (A p).near⟩
  choose g e V using fun p => (A p).based s
  exact ⟨g, e, V, h.zero⟩

end Setting
end GaussianCohomology.Extend
