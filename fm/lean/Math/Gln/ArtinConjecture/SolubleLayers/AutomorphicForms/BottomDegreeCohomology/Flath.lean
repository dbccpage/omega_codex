import Mathlib
open scoped TensorProduct
open Module Function Submodule
namespace ArtinSoluble.X.F3.FlathDecomposition
variable {P V : Type} [AddCommGroup V] [Module ℂ V] {U : P → Type} [∀ w, AddCommGroup (U w)] [∀ w, Module ℂ (U w)]
section
variable (op : ∀ w, Module.End ℂ (U w) →ₐ[ℂ] Module.End ℂ V)

def mon (T : Finset P) : Submonoid (Module.End ℂ V) := .closure {a | ∃ w ∈ T, ∃ A, op w A = a}
def gen (Y : V) (T : Finset P) : Submodule ℂ V := span ℂ ((fun a : Module.End ℂ V => a Y) '' mon op T)
theorem mon_mono : Monotone (mon op) := fun _ _ h => Submonoid.closure_mono fun _ ⟨w, a, b⟩ => ⟨w, h a, b⟩
theorem gen_mono (Y) : Monotone (gen op Y) := fun _ _ h => span_mono (Set.image_mono (mon_mono op h))

variable {op} (comm : ∀ v w, v ≠ w → ∀ A B, Commute (op v A) (op w B))
  (irr : ∀ W : Submodule ℂ V, (∀ w A, W ≤ W.comap (op w A)) → W = ⊥ ∨ W = ⊤) (S : Finset P)
include comm irr

theorem mem_gen {Y y : V} (ne : Y ≠ 0) (h : ∀ w ∉ S, ∃ E, op w E Y = Y ∧ op w E y = y ∧ ∀ A, ∃ c : ℂ, E * A * E = c • E) :
    y ∈ gen op Y S := by
  classical
  have top : ⨆ T, gen op Y T = ⊤ := (irr _ fun w A => iSup_le fun T => span_le.2 (by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_iSup_of_mem (insert w T) (subset_span ⟨op w A * a,
      mul_mem (Submonoid.subset_closure ⟨w, by simp, A, rfl⟩) (mon_mono op (Finset.subset_insert _ _) ha), rfl⟩))).resolve_left
    fun e => ne (e.le (mem_iSup_of_mem ∅ (subset_span ⟨1, one_mem _, rfl⟩)))
  obtain ⟨T, hT⟩ := (mem_iSup_of_directed _ (gen_mono op Y).directed_le).1 (top.ge (mem_top (x := y)))
  replace hT := gen_mono op Y (Finset.subset_union_right (s₁ := S)) hT
  induction T using Finset.induction_on with
  | empty => simpa using hT
  | insert w T _ ih =>
    apply ih
    rw [Finset.union_insert] at hT
    by_cases hw : w ∈ S ∪ T
    · rwa [Finset.insert_eq_of_mem hw] at hT
    obtain ⟨E, h1, h2, h3⟩ := h w fun m => hw (by simp [m])
    have c (A a) (ha : a ∈ mon op (S ∪ T)) : Commute (op w A) a :=
      Submonoid.closure_induction (fun _ ⟨v, hv, B, e⟩ => e ▸ comm _ _ (by rintro rfl; exact hw hv) _ _) (.one_right _)
        (fun _ _ _ _ => .mul_right) ha
    rw [← h2]
    refine (span_le (p := (gen op Y _).comap (op w E))).2 ?_ hT
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, A, rfl⟩ : ∃ b ∈ mon op (S ∪ T), ∃ A, a = b * op w A := by
      refine Submonoid.closure_induction ?_ ⟨1, one_mem _, 1, by simp⟩ ?_ ha
      · rintro _ ⟨v, hv, B, rfl⟩
        rcases Finset.mem_insert.1 hv with rfl | hv
        exacts [⟨1, one_mem _, B, by simp⟩, ⟨_, Submonoid.subset_closure ⟨v, hv, B, rfl⟩, 1, by simp⟩]
      · rintro _ _ - - ⟨a, ha, A, rfl⟩ ⟨b, hb, B, rfl⟩
        exact ⟨_, mul_mem ha hb, A * B, by rw [map_mul, (c A b hb).mul_mul_mul_comm]⟩
    obtain ⟨t, ht⟩ := h3 A
    have e : op w E (op w A Y) = t • Y := by simpa [h1] using congrArg (op w · Y) ht
    show (op w E * b) (op w A Y) ∈ gen op Y _
    rw [c E b hb, End.mul_apply, e, map_smul]
    exact smul_mem _ _ (subset_span ⟨b, hb, rfl⟩)

theorem of_op [DecidableEq S] [∀ w, Nontrivial (U w)] {F : ∀ w, Submodule ℂ (U w)} (pr : ∀ w, U w →ₗ[ℂ] F w) (hpr : ∀ w (v : F w), pr w v = v)
    (line : ∀ w ∉ S, finrank ℂ (F w) = 1) (nd : ∀ w, ∀ y ≠ 0, ∀ u ≠ 0, ∃ μ : Dual ℂ (U w), op w (μ.smulRight u) y ≠ 0)
    (ae : ∃ y ≠ 0, ∃ T : Finset P, ∀ w ∉ T, op w ((F w).subtype ∘ₗ pr w) y = y) :
    ∃ Φ : (⨂[ℂ] w : S, F w) →ₗ[ℂ] V, Injective Φ ∧ (∀ y, y ∈ Φ.range ↔ ∀ w, op w ((F w).subtype ∘ₗ pr w) y = y) ∧
      ∀ (w : S) (T : F w →ₗ[ℂ] F w) (A : Module.End ℂ (U w)), (∀ v, T v = A v) →
        Φ ∘ₗ PiTensorProduct.map (update (fun _ => LinearMap.id) w T) = op w A ∘ₗ Φ := by
  let E w : Module.End ℂ (U w) := (F w).subtype ∘ₗ pr w
  have ex (w) : ∃ u : U w, u ≠ 0 ∧ (w ∉ S → E w u = u ∧ ∀ v, ∃ c : ℂ, E w v = c • u) := by
    by_cases hw : w ∈ S
    · simpa [hw] using exists_ne 0
    obtain ⟨u, a, b⟩ := finrank_eq_one_iff'.1 (line w hw)
    exact ⟨u, by simpa, fun _ => ⟨by simp [E, hpr], fun v => (b (pr w v)).imp fun _ e => congrArg Subtype.val e.symm⟩⟩
  choose u u0 hu using ex
  obtain ⟨Y, ne, h1, h2⟩ : ∃ Y ≠ 0, (∀ w ∉ S, op w (E w) Y = Y) ∧ ∀ w ∈ S, ∀ A : Module.End ℂ _, A (u w) = u w → op w A Y = Y := by
    classical
    obtain ⟨y, y0, T₀, hy⟩ := ae
    have key (T : Finset P) : ∃ Y ≠ 0, ∀ w (A : Module.End ℂ _), (if w ∈ T then A (u w) = u w else op w A y = y) → op w A Y = Y := by
      induction T using Finset.induction_on with
      | empty => exact ⟨y, y0, by simp⟩
      | insert v T _ ih =>
        obtain ⟨Y, ne, h⟩ := ih
        obtain ⟨μ, hμ⟩ := nd v Y ne _ (u0 v)
        refine ⟨_, hμ, fun w A hA => ?_⟩
        rw [← End.mul_apply]
        obtain rfl | n := eq_or_ne w v
        · rw [if_pos (by simp)] at hA
          rw [← map_mul]; congr 2; ext; simp [hA]
        · rw [comm _ _ n, End.mul_apply, h w A (by simpa [n] using hA)]
    obtain ⟨Y, ne, h⟩ := key (S ∪ T₀)
    refine ⟨Y, ne, fun w hw => h _ _ ?_, fun w hw A e => h _ _ (by simp [hw, e])⟩
    split_ifs with m
    exacts [(hu w hw).1, hy w fun k => m (by simp [k])]
  choose μ hμ using fun w => Projective.exists_dual_eq_one ℂ (u0 w)
  obtain ⟨m, m1, ind⟩ : ∃ m : (∀ w : S, Module.End ℂ (U w)) →* Module.End ℂ V, (∀ w A, m (Pi.mulSingle w A) = op w A) ∧
      ∀ (A : ∀ w : S, Module.End ℂ (U w)) (p : V → Prop), (∀ (w : S) y, p y → p (op w (A w) y)) → ∀ y, p y → p (m A y) :=
    ⟨MonoidHom.noncommPiCoprod (fun w : S => (op w).toMonoidHom) fun v w n => comm _ _ (Subtype.val_injective.ne n),
      fun _ _ => MonoidHom.noncommPiCoprod_mulSingle .., fun A p h => Finset.noncommProd_induction .univ (fun w : S => op w (A w))
        (fun _ _ _ _ n => comm _ _ (Subtype.val_injective.ne n) _ _)
        (fun a : Module.End ℂ V => ∀ y, p y → p (a y)) (fun _ _ a b _ h => a _ (b _ h)) (fun _ => id) fun w _ => h w⟩
  have up [d : DecidableEq S] (v : ∀ w : S, U w) (w a) : m (fun w' => (μ w').smulRight (update v w a w')) =
      op w (LinearMap.smulRightₗ (μ w) a) * m (update (fun w : S => (μ w).smulRight (v w)) w 1) := by
    rw [← m1, ← map_mul]; congr 1; funext w'
    obtain rfl | n := eq_or_ne w' w <;> simp [*]
  let Ψ : MultilinearMap ℂ (fun w : S => U w) V := ⟨fun v => m (fun w => (μ w).smulRight (v w)) Y,
    fun v w a b => by simp only [up, map_add]; rfl, fun v w c a => by simp only [up, map_smul]; rfl⟩
  have eqv (A v) : m A (Ψ v) = Ψ fun w => A w (v w) := by
    show (m A * m _) Y = m _ Y
    rw [← map_mul]; congr 2; ext; simp
  have one : Ψ (fun w => u w) = Y := ind _ (· = Y) (by rintro w _ rfl; exact h2 w w.2 _ (by simp [hμ])) Y rfl
  have out (w) (hw : w ∉ S) (v) : op w (E w) (Ψ v) = Ψ v := ind _ (fun y => op w (E w) y = y) (fun v y h => by
    rw [← End.mul_apply, comm w v (fun e => hw (e ▸ v.2)), End.mul_apply, h]) Y (h1 w hw)
  clear_value Ψ
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (⨂[ℂ] w : S, F w) →ₗ[ℂ] V, ∀ v, Φ (PiTensorProduct.tprod ℂ v) = Ψ fun w => v w :=
    ⟨PiTensorProduct.lift (Ψ.compLinearMap fun w => (F w).subtype), by simp⟩
  have hk (w : S) (T : F w →ₗ[ℂ] F w) (A : Module.End ℂ (U w)) (h : ∀ v, T v = A v) :
      Φ ∘ₗ PiTensorProduct.map (update (fun _ => LinearMap.id) w T) = op w A ∘ₗ Φ := by
    ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod, hΦ, ← m1, eqv]
    congr 1; funext w'
    obtain rfl | n := eq_or_ne w' w
    · simp [h]
    · simp [n]
  refine ⟨Φ, (injective_iff_map_eq_zero _).2 fun t ht => ?_, fun y => ⟨?_, fun hy => ?_⟩, hk⟩
  · let b (w : S) := Free.chooseBasis ℂ (F w)
    refine (Basis.piTensorProduct b).ext_elem fun i => ?_
    have e : ((Basis.piTensorProduct b).coord i).smulRight Y = m (fun w => ((b w).coord (i w) ∘ₗ pr w).smulRight (u w)) ∘ₗ Φ := by
      ext v; simp [hΦ, eqv, hpr, Ψ.map_smul_univ, one]
    simpa [ht, ne] using LinearMap.congr_fun e t
  · rintro ⟨t, rfl⟩ w
    refine LinearMap.congr_fun (show op w (E w) ∘ₗ Φ = Φ from ?_) t
    by_cases hw : w ∈ S
    · rw [← hk ⟨w, hw⟩ .id (E w) (by simp [E, hpr]), update_eq_self (⟨w, hw⟩ : S) fun w : S => LinearMap.id (M := F w)]; simp
    · ext; simp [hΦ, out w hw]
  have g := mem_gen comm irr S (y := y) ne fun w hw => ⟨E w, h1 w hw, hy w, fun A => by
    choose c hc using (hu w hw).2
    exact ⟨c (A (u w)), by ext v; simp only [End.mul_apply, LinearMap.smul_apply, hc v, map_smul]; rw [hc, smul_comm]⟩⟩
  rw [← show m (fun w => E w) y = y from ind _ (· = y) (by rintro w _ rfl; exact hy w) y rfl]
  refine (span_le (p := Φ.range.comap (m fun w => E w))).2 ?_ g
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨A, rfl⟩ := (Submonoid.closure_le (S := MonoidHom.mrange m)).2 (by rintro _ ⟨w, hw, A, rfl⟩; exact ⟨_, m1 ⟨w, hw⟩ A⟩) ha
  exact ⟨PiTensorProduct.tprod ℂ fun w => pr w (A w (u w)), by simp [hΦ, ← one, eqv, E]⟩
end

section
variable {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ G V) (σ : Representation ℂ G W)
def Eqv (q : V →ₗ[ℂ] W) : Prop := ∀ g y, q (τ g y) = σ g (q y)
def Iso : Prop := ∀ y : V, ∃ (m : ℕ) (ι : Fin m → W →ₗ[ℂ] V) (q : Fin m → V →ₗ[ℂ] W),
  (∀ a, Eqv σ τ (ι a)) ∧ (∀ a, Eqv τ σ (q a)) ∧ ∑ a, ι a (q a y) = y
variable {τ σ}

theorem Iso.ext (h : Iso τ σ) {y z : V} (e : ∀ q, Eqv τ σ q → q y = q z) : y = z := by
  obtain ⟨m, ι, q, -, a, b⟩ := h (y - z)
  rw [← sub_eq_zero, ← b]; simp [e _ (a _)]

theorem Iso.exists_op (h : Iso τ σ) (schur : ∀ f, Eqv σ σ f → ∃ c : ℂ, ∀ v, f v = c • v) :
    ∃ op : Module.End ℂ W →ₐ[ℂ] Module.End ℂ V, ∀ q, Eqv τ σ q → ∀ A y, q (op A y) = A (q y) := by
  have ex (A : Module.End ℂ W) (y) : ∃ z, ∀ q, Eqv τ σ q → q z = A (q y) := by
    obtain ⟨m, ι, q, hι, -, e⟩ := h y
    refine ⟨∑ a, ι a (A (q a y)), fun r hr => ?_⟩
    choose c hc using fun a => schur (r ∘ₗ ι a) fun g v => by simp [hι a g, hr g]
    simp only [LinearMap.comp_apply] at hc
    conv_rhs => rw [← e]
    simp [hc]
  choose op hop using ex
  replace hop := fun q hq A y => hop A y q hq
  refine ⟨.ofLinearMap (.mk₂ ℂ op ?_ ?_ ?_ ?_) (LinearMap.ext ?_) fun _ _ => LinearMap.ext ?_, hop⟩ <;>
    (intros; exact h.ext fun q hq => by simp [hop q hq])
end

theorem main {G : P → Type} [∀ w, Group (G w)] (τ : ∀ w, Representation ℂ (G w) V) (σ : ∀ w, Representation ℂ (G w) (U w))
    (nt : ∀ w, Nontrivial (U w)) (S : Finset P) [DecidableEq S] (K : ∀ w, Subgroup (G w)) (F : ∀ w, Submodule ℂ (U w))
    (hF : ∀ w v, v ∈ F w ↔ ∀ k ∈ K w, σ w k v = v) (line : ∀ w ∉ S, finrank ℂ (F w) = 1)
    (comm : ∀ v w, v ≠ w → ∀ a b, Commute (τ v a) (τ w b)) (irr : ∀ W : Submodule ℂ V, (∀ w g, W ≤ W.comap (τ w g)) → W = ⊥ ∨ W = ⊤)
    (iso : ∀ w, Iso (τ w) (σ w)) (schur : ∀ w f, Eqv (σ w) (σ w) f → ∃ c : ℂ, ∀ v, f v = c • v)
    (ae : ∃ y ≠ 0, ∃ T : Finset P, ∀ w ∉ T, ∀ k ∈ K w, τ w k y = y) :
    ∃ Φ : (⨂[ℂ] w : S, F w) →ₗ[ℂ] V, Injective Φ ∧ (∀ y, y ∈ Φ.range ↔ ∀ w, ∀ k ∈ K w, τ w k y = y) ∧
      ∀ (w : S) (T : F w →ₗ[ℂ] F w) (I : Type) (s : Finset I) (g : I → G w), (∀ v, T v = ∑ i ∈ s, σ w (g i) v) →
        ∀ t, Φ (PiTensorProduct.map (update (fun _ => LinearMap.id) w T) t) = ∑ i ∈ s, τ w (g i) (Φ t) := by
  choose op hop using fun w => (iso w).exists_op (schur w)
  choose pr hpr using fun w => (F w).subtype.exists_leftInverse_of_injective (ker_subtype _)
  replace hpr (w) (v : F w) : pr w v = v := LinearMap.congr_fun (hpr w) v
  have og (w g) : op w (σ w g) = τ w g := LinearMap.ext fun y => (iso w).ext fun q hq => by rw [hop w q hq, hq]
  have c (w A B) (h : ∀ g, Commute B (τ w g)) : Commute (op w A) B := LinearMap.ext fun y => (iso w).ext fun q hq =>
    (hop w q hq A _).trans (hop w (q ∘ₗ B) (fun g y => (congrArg (fun a : Module.End ℂ V => q (a y)) (h g)).trans (hq g _)) A y).symm
  have fix (w y) : op w ((F w).subtype ∘ₗ pr w) y = y ↔ ∀ k ∈ K w, τ w k y = y := by
    refine ⟨fun e k hk => (iso w).ext fun q hq => ?_, fun e => (iso w).ext fun q hq => ?_⟩
    · rw [hq, ← e, hop w q hq]; exact (hF w _).1 (pr w _).2 k hk
    · rw [hop w q hq]; exact congrArg Subtype.val (hpr w ⟨q y, (hF w _).2 fun k hk => by rw [← hq, e k hk]⟩)
  obtain ⟨Φ, a, b, d⟩ := of_op (op := op) (fun v w n A B => c _ _ _ fun g => c _ _ _ (comm v w n g))
    (fun W h => irr W fun w g => og w g ▸ h w _) S pr hpr line (fun w y y0 u u0 => by
      by_contra! h
      refine y0 ((iso w).ext fun q hq => ?_)
      rw [map_zero, ← forall_dual_apply_eq_zero_iff ℂ]
      exact fun μ => by simpa [hop w q hq, u0] using congrArg q (h μ)) (by simpa only [fix] using ae)
  refine ⟨Φ, a, by simpa only [fix] using b, fun w T I s g h t => ?_⟩
  simpa [og] using LinearMap.congr_fun (d w T (∑ i ∈ s, σ w (g i)) fun v => by simp [h]) t

end ArtinSoluble.X.F3.FlathDecomposition
