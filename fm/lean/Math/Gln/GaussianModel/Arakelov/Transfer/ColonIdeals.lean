import Gln.GaussianModel.Arakelov.Transfer.Sections

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace Arakelov.Transfer
open GaussianCohomology Matrix Filter Topology GaussianVarieties GaussianFoundations.Laurent RamanujanBound
open Fintype (card linearCombination)
open Maass (Scale)
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)
variable {τ : Scale} {U : Ruler} {𝔽 F R σ ν J : Type} [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R}
  [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype J] {b w K d D : ℕ} (ι : Link τ U b) (ρ : Realisation τ γ 𝔽) (l : Spare ⊕ σ ↪ Site)
  {S : Blocks} {X : Variety Qbar} [e : Embedded X S] (E : Expansion σ S K) {𝔉 : Digit.Frame X d} {u : U → ℕ} {g g' : U → X.G} {h : U → S.ι → ℕ} {a a' : S.ι → ℝ}

theorem dim_comap (basis : 𝔉.IsBasis) (g) (Y : Submodule Qbar X.A) : dim (Y.comap (linearCombination Qbar (𝔉.vec g))) = dim (X.deg g ⊓ Y) := by
  rw [← dim_map (linearCombination Qbar (𝔉.vec g)) fun x _ z => funext fun p => by simpa [Fintype.linearCombination_apply, basis g] using congr(𝔉.cov g p $z), Submodule.map_comap_eq]
  congr 2; exact le_antisymm (fun _ ⟨_, h⟩ => h ▸ Submodule.sum_smul_mem _ _ fun _ _ => 𝔉.vec_mem ..) fun _ m => ⟨_, 𝔉.sum m⟩

theorem injective_of_size {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (W i)] {l} {P : Place σ V} {Q : Place σ W} {A} (adm : Entries Adm A)
    (h : Tendsto (fun i => (card (V i) / τ.N i ^ card σ : ℝ)) τ.𝒰 (𝓝 (size (ρ.legs.mat l P Q A).vecMulLinear.range))) :
    ∀ x ∈ (ρ.legs.mat l P P fun _ => 1).vecMulLinear.range, (ρ.legs.mat l P Q A).vecMulLinear x = 0 → x = 0 := by
  have a := ρ.noGain l P P (.one (Adm.const 1))
  have b := realModuleDim_inf_ker_add_map (ρ.legs.mat l P Q A).vecMulLinear (ρ.legs.mat l P P fun _ => 1).vecMulLinear.range
  rw [tendsto_nhds_unique (tendsto_share P _) (h.congr fun i => by rw [dim, ← GaussianVarieties.Transfer.rank_rows, rank_one])] at a
  rw [← range_mul, ρ.legs.mat_mul _ _ _ (.one (Adm.const 1)) adm, funext fun i => Matrix.one_mul (A i)] at b
  exact fun x m z => (eq_bot_of_null (moduleDim_eq_zero_iff_realDim_nonpos.2 ((add_le_iff_nonpos_left).1 (b.trans_le a)))).le ⟨m, z⟩

theorem axes_pow (v : S.ι → ℕ) (c) : e.reduce (S.axes Qbar v c) ^ D = Jets.mon e (S.axis c) (D • v) := by
  simp [Blocks.axes, Jets.mon, ← Finset.prod_pow, ← pow_mul, mul_comm D]; rfl

theorem mem_mark_of_axes {m : S.Mark} {n v} {f : X.A} (h : ∀ c, f * Jets.mon e (S.axis c) v ∈ mark X m n) : f ∈ mark X m n := by
  have k (f) : e.reduce f ∈ mark X m n ↔ S.reduce f ∈ (m.ideal (S.units n)).map S.reduce := by
    rw [mark, Submodule.restrictScalars_mem, ← Ideal.mem_comap, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ e.surjective, Ideal.comap_map_of_surjective S.reduce Ideal.Quotient.mk_surjective]
    congr! 2; exact Ideal.ext fun _ => e.reduce_eq_zero.trans Ideal.Quotient.eq_zero_iff_mem.symm
  obtain ⟨f, rfl⟩ := e.surjective f
  exact (k f).2 (Blocks.Mark.mem_of_axes (v := v) fun c => map_mul S.reduce .. ▸ (k _).1 (by simpa [Blocks.axes] using! h c))

theorem Expansion.transfer [U.Allows S] (legs : ∀ t : ℝ, S.vol (S.units t) = t ^ card σ) (basis : 𝔉.IsBasis) (c : U.Close b u g h a) (c' : U.Close b u g' (fun i => D • S.units (u i) + h i) a')
    {m : J → S.Mark} {G : J → ∀ k, Finset _} (high : ∀ j k, IsHigh (m j k) (S.moving k) (G j k) D)
    (simple : ∀ j k, ∀ f ∈ G j k, E.map (.rename (Sigma.mk k) f) ∈ E.fibre.simple E.Φ (S.moving k)) (inj : ∀ᶠ i in U.l, ∀ f ∈ X.deg (g' i), E.hom f ∈ deep _ σ (U.w i) → f = 0)
    (P : Place σ fun i => 𝔉.V (g (ι i))) (Q : Place σ fun i => 𝔉.V (g' (ι i))) {Z : J → _} (marks : ∀ j, IsMark ρ.legs (.trans .inr l) P Q (m j) (Z j)) :
    (∀ j, Tendsto (fun i => dim (ordinary 𝔉 (m j) (τ.N i) (g' (ι i))) / τ.N i ^ card σ) τ.𝒰 (𝓝 (size (Z j)))) ∧
      (∀ j, Tendsto (fun i => dim (ordinary 𝔉 (m j) (τ.N i) (g (ι i))) / τ.N i ^ card σ) τ.𝒰 (𝓝 (size (colon ρ.legs (.trans .inr l) P Q D (Z j))))) ∧
      ∀ {α : Type} [Fintype α] (f : J → α → F) {s : ℕ → U} {p : ℕ → _}, Tendsto s γ.filter U.l → (∀ n, u (s n) = γ.n n ∧ g (s n) = e.degree (p n)) →
        Tendsto (fun n => size (Problem.sol (.range fun j => (m j, fun p => γ.lift (f j p) n)) (S.units (γ.n n)) (p n)) / γ.n n ^ card σ) γ.filter
          (𝓝 (size (solutions (colon ρ.legs (.trans .inr l) P Q D ⊤) (fun j => colon ρ.legs (.trans .inr l) P Q D (Z j)) (ρ.coef <| f · ·)))) := by
  let x (j i) := Jets.mon e (S.axis j) (D • S.units (u i))
  have paced (k) := (c.units k).mul D
  choose z hz inv using fun j => show ∃ z ∈ E.fibre.powers U E.Φ, ∀ i, z i * E.hom (x j i) = 1 by
    choose y m inv using fun k => (E.coord ⟨k, S.axis j k⟩).2
    exact ⟨_, prod_mem (t := .univ) fun k _ => Fibre.pow_mem_powers (m k) (Ruler.Allows.free k) (paced k) (.inl (.of_mul_eq_one_right _ (inv k))), by simp [x, hom_mon, ← Finset.prod_mul_distrib, ← mul_pow, mul_comm (y _), inv]⟩
  have deg : ∀ᶠ i in U.l, ∀ j, x j i ∈ X.deg (g' i - g i) := (c.eq.and c'.eq).mono fun i h j => by rw [h.1, h.2, unit_add, add_sub_cancel_right]; exact mon_mem ..
  have shift (j i f) : E.ex (z j i) (U.w i) (f * x j i) = E.ex 1 _ f := by rw [ex_mul, inv]
  replace inj : ∀ᶠ i in U.l, ∀ j, ∀ f ∈ X.deg (g' i), E.ex (z j i) (U.w i) f = 0 → f = 0 :=
    inj.mono fun i h j f m k => h f m ((Ideal.unit_mul_mem_iff_mem _ (.of_mul_eq_one _ (inv j i))).1 (jet_eq_zero.1 k))
  have inj₀ : ∀ᶠ i in U.l, ∀ f ∈ X.deg (g i), E.ex 1 (U.w i) f = 0 → f = 0 :=
    (inj.and deg).mono fun i h f m k => (Jets.mon_regular ..).2 _ (h.1 0 _ (X.mul_mem m (h.2 0) (by simp)) ((shift ..).trans k))
  have injective {g h a z} (hz) (c : U.Close b u g h a) (P) (inj : ∀ᶠ i in U.l, ∀ f ∈ X.deg (g i), E.ex (z i) (U.w i) f = 0 → f = 0) :=
    injective_of_size ρ (l := .trans .inr l) (P := P) (Q := ι.place σ _) (E.adm_mat ι 𝔉 (z := z) hz c) <| by
      rw [(E.pair_sections ι ρ l 𝔉 legs hz c P).size_eq]
      exact (tendsto_share (ι.place σ _) _).congr' ((ι.tendsto.eventually inj).mono fun i h => by
        beta_reduce; rw [dim_map _ h, ← inf_top_eq (X.deg _), ← dim_comap basis]; simp [dim, Submodule.comap_top])
  have adm {f} (h : Admissible f) : Entries Adm fun i => 𝔉.mat (g (ι i)) (g' (ι i)) (f i) := c'.adm_cov ι 𝔉 (each_mul (c.each_vec ι 𝔉) h)
  have whole {A} (h : Entries Adm A) : (ρ.legs.mat (.trans .inr l) P Q A).vecMulLinear.range ≤ (ρ.legs.mat (.trans .inr l) Q Q fun _ => 1).vecMulLinear.range := by
    rintro _ ⟨v, rfl⟩; exact ⟨v ᵥ* ρ.legs.mat (.trans .inr l) P Q A, by simp [ρ.legs.mat_mul _ _ _ h (.one (Adm.const 1))]⟩
  have lim (j k) := (tendsto_share (ι.place σ _) fun i => (X.deg (g' (ι i)) ⊓ mark X (m j) (u (ι i))).map (E.ex (z k (ι i)) _)).congr'
    (f₂ := fun i => dim (ordinary 𝔉 (m j) (τ.N i) (g' (ι i))) / τ.N i ^ card σ) <| (ι.tendsto.eventually inj).mono fun i h => by
      beta_reduce; rw [dim_map (Y := _ ⊓ _) _ fun f m => h k f m.1, ← dim_comap basis, c.unit_eq]; rfl
  have le (j k) := le_of_forall_gt_imp_ge_of_dense fun r lt => (marks j).realDimLeOfFinrankLe (r := r) (((lim j k).eventually_le_const lt).mono fun i =>
    (div_le_iff₀ (by have := τ.N_pos i; positivity)).1)
  have pair (j k) := E.pair_mark ι ρ l 𝔉 legs (hz k) c c' (high j) (simple j) P Q (le_inf (marks j).le (iSup₂_le fun _ h => iSup_le fun _ => whole (adm h)))
    ((sizes.mono inf_le_left).trans (le j k))
  refine ⟨fun j => ?_, ?_⟩
  · rw [size, (le j 0).antisymm ((pair j 0).size_eq.ge.trans (((le_add_of_nonneg_left realModuleDim_nonneg).trans (realModuleDim_inf_ker_add_map ..).le).trans (sizes.mono inf_le_left)))]
    exact lim j 0
  have all := E.pair_sections ι ρ l 𝔉 legs (one_mem _) c P
  have xadm (k) : Admissible fun i => x k (ι i) := (E.mon_mem_terms (h := fun i => D • S.units (u i)) ι paced _).2
  have mul (k) := E.mat_mul ι ρ 𝔉 (hz k) c c' (xadm k) ((ι.tendsto.eventually deg).mono fun _ h => h k) (.trans .inr l) P Q
  simp only [inv] at mul
  have comm {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (P : Place σ V) (Q : Place σ W) (A t) (v : _ → 𝔽) :
      (v · * ρ.coef t) ᵥ* ρ.legs.mat (.trans .inr l) P Q A = fun k => (v ᵥ* ρ.legs.mat (.trans .inr l) P Q A) k * ρ.coef t := by
    ext; simp [vecMul, dotProduct, Finset.sum_mul, Action.mat, mul_assoc, (ρ.commute ..).eq]
  suffices low : ∀ j, ι.Pair ρ l (fun i => (X.deg (g i) ⊓ mark X (m j) (u i)).map (E.ex 1 _)) (((ρ.legs.mat (.trans .inr l) P P fun _ => 1).vecMulLinear.range ⊓
      colon ρ.legs (.trans .inr l) P Q D (Z j)).map (ρ.legs.mat (.trans .inr l) P (ι.place σ _) fun i => E.mat 𝔉 ((1 : U → _) (ι i)) (U.w (ι i)) (g (ι i))).vecMulLinear) by
    refine ⟨fun j => ?_, fun f s p hs hp => ?_⟩
    · have e := (low j).size_eq
      rw [inf_eq_right.2 (show colon ρ.legs _ P Q D (Z j) ≤ _ from inf_le_left)] at e
      rw [show size (colon ρ.legs (.trans .inr l) P Q D (Z j)) = _ from .trans (by
        rw [size, ← realModuleDim_inf_ker_add_map (ρ.legs.mat (.trans .inr l) P (ι.place σ _) fun i => E.mat 𝔉 ((1 : U → _) (ι i)) (U.w (ι i)) (g (ι i))).vecMulLinear,
          (Submodule.eq_bot_iff (colon ρ.legs _ P Q D (Z j) ⊓ _)).2 fun x m => by exact injective (one_mem _) c P inj₀ x m.1.1 m.2]; simp) e]
      exact (tendsto_share (ι.place σ _) _).congr' ((ι.tendsto.eventually inj₀).mono fun i h => by
        beta_reduce; rw [dim_map (Y := _ ⊓ _) _ fun f m => h f m.1, ← dim_comap basis, c.unit_eq]; rfl)
    rw [show colon ρ.legs _ P Q D ⊤ = _ from inf_eq_left.2 (by simp), solutions_eq, ← size_solve_map (f' := fun j p => (LinearMap.mulRight 𝔽 (ρ.coef (f j p))).compLeft _) _
      (injective (one_mem _) c P inj₀) (by rintro j p _ ⟨v, rfl⟩; exact ⟨⟨_, comm ..⟩, (comm ..).symm⟩)]
    refine (Link.Pair.tendsto (ι := ι) (ρ := ρ) (l := l) (T := fun j i => (j.elim (X.deg (g i)) fun j => X.deg (g i) ⊓ mark X (m j) (u i)).map (E.ex 1 _))
      (T' := fun j => Submodule.map _ (j.elim (ρ.legs.mat (.trans .inr l) P P fun _ => 1).vecMulLinear.range fun j => (ρ.legs.mat (.trans .inr l) P P fun _ => 1).vecMulLinear.range ⊓ colon ρ.legs _ P Q D (Z j))) (Option.forall.2 ⟨?_, low⟩) f hs (by simp [c.unit, hp])).congr'
      ((hs.eventually inj₀).mono fun n k => by beta_reduce; rw [size_sol _ ((hp n).2 ▸ k)]; simp [hp])
    · rw [Option.elim_none, ← range_mul, ρ.legs.mat_mul _ _ _ (.one (Adm.const 1)) (E.adm_mat ι 𝔉 (one_mem _) c)]; simpa using all
  intro j
  convert (all.inf (.iInf (pair j))).congr ((inj.and deg).mono fun i h => le_antisymm ?_ ?_) using 1
  · simp only [colon, inf_left_idem, axes_pow, ← c.unit_eq ι]
    ext; simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]; constructor
    · rintro ⟨v, m, rfl⟩
      exact ⟨⟨v, rfl⟩, fun k => ⟨_, ⟨m.2 k, whole (adm (xadm k)) ⟨v, rfl⟩⟩, (vecMul_vecMul ..).trans congr(v ᵥ* $(mul k))⟩⟩
    · rintro ⟨m, k⟩
      rw [← funext fun i => Matrix.one_mul (E.mat 𝔉 _ _ (g (ι i))), ← ρ.legs.mat_mul _ P _ (.one (Adm.const 1)) (E.adm_mat ι 𝔉 (one_mem _) c), range_mul] at m
      obtain ⟨v, n, rfl⟩ := m
      exact ⟨v, ⟨n, fun t => (k t).elim fun y ⟨m, q⟩ => sub_eq_zero.1 (injective (hz t) c' Q (inj.mono fun _ h => h t) _ (sub_mem m.2 (whole (adm (xadm t)) ⟨v, rfl⟩))
        (by rw [map_sub, q]; simp [mul])) ▸ m.1⟩, rfl⟩
  · rintro _ ⟨v, m, rfl⟩
    exact ⟨⟨v, m.1, rfl⟩, (Submodule.mem_iInf _).2 fun k => ⟨_, ⟨X.mul_mem m.1 (h.2 k) (by simp), Ideal.mul_mem_right _ _ m.2⟩, shift ..⟩⟩
  · rintro _ ⟨⟨v, n, rfl⟩, k⟩
    exact ⟨v, ⟨n, mem_mark_of_axes fun t => ((Submodule.mem_iInf _).1 k t).elim fun y ⟨m, q⟩ =>
      sub_eq_zero.1 (h.1 t _ (sub_mem m.1 (X.mul_mem n (h.2 t) (by simp))) (by simp [q, shift])) ▸ m.2⟩, rfl⟩

end Arakelov.Transfer
