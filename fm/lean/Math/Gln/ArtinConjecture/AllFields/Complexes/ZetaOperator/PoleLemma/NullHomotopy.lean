import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.CyclicGroupDefs
import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.TopHomology
import Gln.ArtinConjecture.AllFields.Chains.Pullback
import Gln.ArtinConjecture.AllFields.Chains.AcyclicCarriers
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.Pol
open Ch Function
open ArtinSoluble.Z.K (map_cob cob_congr cob_cob cob_cons)
variable {R G Γ I J 𝒜 𝓜 Z B B' C M : Type} [CommRing R] [Group G] [Group Γ] [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
  {Ψ : Sys R Γ J B} [AddCommGroup M] [DifferentialGrading M]

theorem exists_tower [Module R M] {τ : Representation R Γ M} {car e F} (h : Ψ.IsCarrier τ car e) (hF : Ψ.IsLift τ car e F)
    (z : ∀ i, ∀ a ∈ Ψ.sub [i], Bounds (car [i]) e (F [i] a)) (P : ℕ → Module.End R M) (hom : ∀ k, IsHom 0 (P k))
    (eqv : ∀ k γ x, P k (τ γ x) = τ γ (P k x)) (mem : ∀ k s, ∀ x ∈ car s, P k x ∈ car s) (sq : ∀ k x, P (k + 1) (P k x) = 0)
    (inv : ∀ s, ∀ a ∈ Ψ.sub s, P 0 (F s a) = 0) :
    ∃ H : ℕ → List J → B → M, (∀ k : ℕ, Ψ.IsLocal τ car (e + k + 1) (H k)) ∧ ∀ k s, ∀ a ∈ Ψ.sub s,
      (-1 : ℤ) ^ k • d (H k s a) + cob (H k · a) s = if k = 0 then F s a else -P (k - 1) (H (k - 1) s a) := by
  let Q (k : ℕ) (F H : List J → B → M) := Ψ.IsLocal τ car (e + k + 1) H ∧ ∀ s, ∀ a ∈ Ψ.sub s, (-1 : ℤ) ^ k • d (H s a) + cob (H · a) s = F s a
  have step (k H) : ∃ H', ∀ F, Q k F H → (∀ s, ∀ a ∈ Ψ.sub s, P k (F s a) = 0) → Q (k + 1) (fun s a => -P k (H s a)) H' := by
    obtain ⟨F, ⟨l, eq⟩, z⟩ | no := em (∃ F, Q k F H ∧ ∀ s, ∀ a ∈ Ψ.sub s, P k (F s a) = 0); swap
    · exact ⟨0, fun F a b => (no ⟨F, a, b⟩).elim⟩
    have l' : Ψ.IsLocal τ car (e + k + 1) fun s a => (-1 : ℤ) ^ k • P k (H s a) := .zsmul ⟨by simp [l.nil],
      fun s => .of_comb fun r a x b y => by simp [(l.lin s).comb r x y], fun s a m => by simpa using (hom k).deg (l.deg s a m),
      fun s a m => mem k s _ (l.mem s a m), fun γ s a m => by rw [l.eqv γ s a m, eqv]⟩ _
    have cl (s a) (m : a ∈ Ψ.sub s) : d ((-1 : ℤ) ^ k • P k (H s a)) + (-1 : ℤ) ^ k • cob (fun s => (-1 : ℤ) ^ k • P k (H s a)) s = 0 := by
      rw [← z s a m, ← eq s a m, ArtinSoluble.Z.K.cob_smul, smul_smul, ← mul_pow]
      simp [(hom k).comm, map_cob]
    obtain ⟨H', a, b, -⟩ := h.extend (n := 0) l' .zero (fun s k a _ => by simp [show s = [] by simpa using k, l.nil]) cl (by omega) fun s k a m => by
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 k
      simp only [cob_cons, ArtinSoluble.Z.K.cob_nil, sub_self, smul_zero, add_zero]
      by_cases b : Ψ.sub [i] = ⊥
      · exact ⟨0, zero_mem _, zero_mem _, by simp [show a = 0 by simpa [b] using m, (l.lin _).zero]⟩
      exact h.exact _ (by simp) b _ (by omega) _ (l'.mem _ a m) (l'.deg _ a m) (by simpa [cob_cons, l.nil] using cl _ a m)
    refine ⟨H', fun _ _ _ => ⟨by simpa [add_assoc] using a, fun s a m => ?_⟩⟩
    rw [b s a m, ← smul_add, smul_smul, pow_succ', mul_assoc, ← mul_pow]; simp
  choose next hn using step
  obtain ⟨H₀, l, eq⟩ := h.exists_null hF z
  let H (k : ℕ) : List J → B → M := k.rec H₀ next
  have this (k) : Q k (fun s a => if k = 0 then F s a else -P (k - 1) (H (k - 1) s a)) (H k) := by
    induction k with
    | zero => exact ⟨by simpa [H] using l, fun s a m => by simp [H, eq s a m]⟩
    | succ k ih => exact hn k (H k) _ ih fun s a m => by cases k <;> simp [inv s a m, sq]
  exact ⟨H, fun k => (this k).1, fun k => (this k).2⟩

variable {𝔉 : Fib G I} {A : Type} [AddCommGroup A] [Module R A]

variable (𝔉 Ψ) in
def above : Fib (G × Γ) (I × J) := ⟨fun γ => Prod.map (𝔉.act γ.1) (Ψ.act γ.2), fun r => 𝔉.ok (r.map Prod.fst), fun r => 𝔉.bd (r.map Prod.fst)⟩

theorem valid_over (v : 𝔉.Valid) (w : Ψ.Valid) : (above Ψ 𝔉).Valid where
  act_one _ := Prod.ext (v.act_one _) (w.act_one _)
  act_mul _ _ _ := Prod.ext (v.act_mul ..) (w.act_mul ..)
  free _ _ h := Prod.ext (v.free _ _ (congrArg Prod.fst h)) (w.free _ _ (congrArg Prod.snd h))
  admissibleAnti₂ _ _ h := v.admissibleAnti₂ (List.map_subset _ h)
  bd_anti _ _ h := v.bd_anti (List.map_subset _ h)
  admissibleAct γ s h := by simpa [above, comp_def] using v.admissibleAct γ.1 _ h
  bd_act γ s h := by simpa [above, comp_def] using v.bd_act γ.1 _ h

theorem bounds_fst {Φ : Sys R G (I × J) A} {Φ' : Sys R G I A} (v : Φ.Valid) (v' : Φ'.Valid) (act : ∀ γ i, Φ.act γ i = (Φ'.act γ i.1, i.2))
    (ρ : Φ.ρ = Φ'.ρ) (sub : ∀ r, Φ.sub r = Φ'.sub (r.map Prod.fst)) (null : ∀ r, Φ.null r = Φ'.null (r.map Prod.fst)) :
    ∃ pr : Φ.Ch →ₗ[R] Φ'.Ch, IsHom 0 pr ∧ (∀ r a, pr (Φ.of r a) = Φ'.of (r.map Prod.fst) a) ∧ ∀ s : List J, s ≠ [] → ∀ e,
      ∀ x ∈ Φ.chainsOnVertices {i | i.2 ∈ s}, x ∈ DifferentialGrading.X e → d x = 0 → (∃ y, d y = pr x) → Bounds (Φ.chainsOnVertices {i | i.2 ∈ s}) e x := by
  have lin (S : Submodule R A) : LinOn S id := ⟨by simp, by simp⟩
  have m : Φ.IsMap Φ' id Prod.fst id := ⟨by simp [act], by simp [lin], by simp [ρ], by simp [sub], by simp [null]⟩
  refine ⟨_, m.isHom v v', fun r a => ?_, fun s ne e x mem deg cl ⟨y, hy⟩ => ?_⟩
  · by_cases h : a ∈ Φ.sub r
    · exact m.map_of h
    · rw [Sys.of_eq_zero (.inr (.inl h)), Sys.of_eq_zero (.inr (.inl (sub r ▸ h))), map_zero]
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil s ne
  have m' : Φ'.IsMap Φ id (·, j) id := ⟨by simp [act], by simp [lin], by simp [ρ], by simp [sub, comp_def], by simp [null, comp_def]⟩
  obtain ⟨H, -, eq⟩ := m.htpy_retract m' v (fun _ => rfl) fun r ne a h => by
    simp only [sub, null] at h ⊢
    exact ⟨rfl, v'.sub_anti (by simpa) (by simp [comp_def]) h, fun h => v'.null_anti (by simpa) (by simp [comp_def]) h⟩
  obtain ⟨y, rfl⟩ : ∃ y, d y = x := ⟨Φ'.map Φ (·, j) id y - H x, by
    have := eq x
    rw [cl, map_zero, add_zero] at this
    simp [(m'.isHom v' v).comm, hy, ← this]⟩
  exact v.bounds_over (r := fun i => (i.1, if i.2 ∈ s then i.2 else j)) ⟨by simp [act], by simp [lin], by simp, by simp [sub, comp_def], by simp [null, comp_def]⟩
    (fun i => by dsimp; split_ifs <;> assumption) (by simp +contextual) mem deg

theorem chainsOnVertices_ind {Φ : Sys R G I A} {N : Type} [AddCommGroup N] [Module R N] (f : Φ.Ch →ₗ[R] N) (S : Submodule R N) {V x} (hx : x ∈ Φ.chainsOnVertices V)
    (h : ∀ s, ∀ a ∈ Φ.sub s, (∀ i ∈ s, i ∈ V) → f (Φ.of s a) ∈ S) : f x ∈ S := by
  refine (Submodule.span_le (p := S.comap f)).2 ?_ hx
  rintro _ ⟨s, a, k, rfl⟩
  by_cases m : a ∈ Φ.sub s
  exacts [h s a m k, by simp [Sys.of_eq_zero (.inr (.inl m))]]

omit [DifferentialGrading M] in
theorem ez_cons_singleton (c : List (I × J) → M) (i t j) : ez c (i :: t) [j] = c ((i :: t).map (·, j)) := by
  induction t generalizing c i with
  | nil => simp [ez]
  | cons i' t ih => rw [ez, ih]; simp [ez]

variable {q D : ℕ} [MulAction Γ 𝓜] [AddCommGroup C] [Module R C] [Module (Cyc R q) C] [IsScalarTower R (Cyc R q) C] [Module (Cyc R q) M]
  (𝔉) (ρ : Representation R (G × Γ) (Z → R)) (Y : Submodule R (Z → R)) (P : ℕ → Module.End R (Z → R)) (Ψ' : Sys R Γ J B') (𝒮 : Submodule R B')
  (Θ : Sys (Cyc R q) (G × Γ) (I × J) C) (π : 𝓜 → B' →ₗ[R] (Z → R) →ₗ[R] C)

structure IsPairing : Prop where
  eqv_P : ∀ k γ κ, P k (ρ γ κ) = ρ γ (P k κ)
  mem_P : ∀ k, ∀ κ ∈ Y, P k κ ∈ Y
  sq : ∀ k κ, P (k + 1) (P k κ) = 0
  per : ∀ m f k κ, π m f (P k κ) = per R q k • π m f κ
  base : Ψ'.Valid
  const : ∀ s, Ψ'.sub s = 𝒮
  valid : Θ.Valid
  act : Θ.act = (above Ψ' 𝔉).act
  fin : ∀ f ∈ 𝒮, ∃ T : Finset 𝓜, ∀ m ∉ T, π m f = 0
  eqv : ∀ m, ∀ f ∈ 𝒮, ∀ (γ : G × Γ) κ, π (γ.2 • m) (Ψ'.ρ γ.2 f) (ρ γ κ) = Θ.ρ γ (π m f κ)
  sub : ∀ m, ∀ f ∈ 𝒮, ∀ κ ∈ Y, ∀ r, π m f κ ∈ Θ.sub r
  null : ∀ m, ∀ f ∈ 𝒮, ∀ κ (r : List (I × J)), 𝔉.bd (r.map Prod.fst) ∨ 𝔉.ok (r.map Prod.fst) ∧ f ∈ Ψ'.null (r.map Prod.snd) → π m f κ ∈ Θ.null r

variable {𝔉 ρ Y P Ψ' 𝒮 Θ π} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {c : List 𝒜 → List I → ℤ}

theorem IsPairing.htpy (h : IsPairing 𝔉 ρ Y P Ψ' 𝒮 Θ π) (act : Ψ'.act = Ψ.act) (st : ∀ γ, ∀ κ ∈ Y, ρ γ κ ∈ Y) {mv k ℓ}
    (pl : 𝔉.IsPull α good Ψ ((above Ψ 𝔉).sys (fun γ => ρ γ) Y) mv k ℓ) (hc : 𝔉.IsFam D α good c) (top : ∀ s, Ψ.sub s = ⊤) [Module.Projective R B]
    (δ : 𝓜 → B) (hδ : ∀ γ m, δ (γ • m) = Ψ.ρ γ (δ m)) {ρ₁ : Representation R G (Z → R)} (hρ : ∀ γ, ρ (γ, 1) = ρ₁ γ)
    (ex : ∀ n > D, ExactAt (𝔉.sys (fun γ => ρ₁ γ) Y).Ch (n : ℕ)) (zero : ∀ j b, ∃ y, d y = Fn.ch 𝔉 ρ₁ Y (Pl.coef c ℓ (k b) [j]))
    (inv : ∀ b (g : (J → 𝒜) → ℤ), P 0 (fun z => g (ℓ · z) • k b z) = 0) (push : Θ.Ch →ₗ[Cyc R q] M) (hom : IsHom (-D) push) (T : Ψ'.Ch →+ M)
    (val : ∀ s, ∀ f ∈ 𝒮, T (Ψ'.of s f) = ∑ᶠ m, 𝔉.pull D c ℓ (fun r κ => push (Θ.of r (π m f κ))) s (k (δ m))) :
    Htpy R 0 (fun x => (.of (T x) : Fix R q M)) 0 := by
  let _ : Module R M := .compHom M (algebraMap R (Cyc R q))
  have all (s b) : b ∈ Ψ.sub s := by simp [top]
  have v := pl.valid.res (.inl G Γ) fun _ _ => congrArg Prod.fst
  obtain ⟨τ, hτ⟩ := pl.valid.exists_deck (.inl G Γ) (.snd G Γ) (fun _ _ => congrArg Prod.fst) (by ext ⟨a, b⟩; simp [Subgroup.mem_prod, eq_comm]) Prod.snd_surjective
  have lift := pl.isLift hc τ fun γ => (hτ (1, γ)).1
  let Φ := ((above Ψ 𝔉).sys (fun γ => ρ γ) Y).res (MonoidHom.inl G Γ)
  have τ_of (γ r κ) : τ γ (Φ.of r κ) = Φ.of (r.map ((above Ψ 𝔉).act (1, γ))) (ρ (1, γ) κ) := (hτ (1, γ)).2.2 r κ
  have τ_mem (γ) {r κ} (m : κ ∈ Φ.sub r) : ρ (1, γ) κ ∈ Φ.sub (r.map ((above Ψ 𝔉).act (1, γ))) := pl.valid.sub_act (1, γ) r κ m
  have sub {r κ} : κ ∈ Φ.sub r ↔ κ ∈ Y ∧ (κ ≠ 0 → 𝔉.ok (r.map Prod.fst)) := Fn.mem_sub (𝔉 := above Ψ 𝔉) (ρ := ρ)
  have null {r κ} : κ ∈ Φ.null r ↔ (κ ≠ 0 → 𝔉.bd (r.map Prod.fst)) := Fn.mem_null (𝔉 := above Ψ 𝔉) (ρ := ρ) (S := Y)
  obtain ⟨pr, prh, pr_of, bd⟩ := bounds_fst v (Fn.valid_sys (ρ := ρ₁) (S := Y) hc.valid fun γ => hρ γ ▸ st _) (fun _ _ => Prod.ext rfl (pl.base.act_one _))
    (funext fun γ => congrArg DFunLike.coe (hρ γ)) (fun _ => rfl) fun _ => rfl
  have mP (k) : Φ.IsMap Φ id id (P k) := ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => h.eqv_P ..,
    fun r _ κ m => by rw [List.map_id]; exact sub.2 ⟨h.mem_P k κ (sub.1 m).1, fun n => (sub.1 m).2 (ne_zero_of_map n)⟩,
    fun r _ κ _ m => by rw [List.map_id]; exact null.2 fun n => null.1 m (ne_zero_of_map n)⟩
  have P_of (k) {r κ} (m : κ ∈ Φ.sub r) : Φ.map Φ id (P k) (Φ.of r κ) = Φ.of r (P k κ) := by simpa using (mP k).map_of m
  obtain ⟨H, loc, eq⟩ := exists_tower (M := Φ.Ch) (τ := τ) (car := fun s => Φ.chainsOnVertices {i | i.2 ∈ s}) ⟨pl.base, fun s _ => .of_equiv (LinearEquiv.ofTop _ (top s)).symm, v.isDifferentialGraded₂, fun γ => (hτ (1, γ)).2.1,
      fun t s _ le => by refine Submodule.span_mono ?_; exact fun _ ⟨r, κ, a, e⟩ => ⟨r, κ, fun i m => le (a i m), e⟩,
      fun γ s x m => chainsOnVertices_ind (τ γ) _ m fun r κ _ a => Submodule.subset_span
        ⟨_, _, List.forall_mem_map.2 fun i m => List.mem_map_of_mem (a i m), (τ_of γ r κ).symm⟩,
      fun s ne _ n gt x m deg cl => bd s ne n x m deg cl (by
        lift n to ℕ using by omega
        exact ex n (by omega) _ (by simpa using prh.deg deg) (by rw [prh.comm, cl, map_zero]))⟩ lift
    (fun j b m => bd _ (by simp) _ _ (lift.mem _ b m) (by simpa using lift.deg _ b m) (by simpa [cob_cons] using lift.closed _ b m) ((zero j b).imp fun y e => by
      rw [e, pl.map_pull hc m pr (by simp)]
      simp only [pr_of, Fib.pull, List.length_singleton, Finset.sum_range_one, zero_add, Nat.sub_self, mul_zero, pow_zero, one_smul]
      refine congrArg 𝔉.sum (funext fun t => ?_)
      cases t
      · simp [ez]
      · simp only [List.drop_zero, ez_cons_singleton, List.map_map, comp_def, List.map_id']; rfl))
    (fun k => Φ.map Φ id (P k)) (fun k => (mP k).isHom v v)
    (fun k γ x => by
      induction x using Sys.Ch.ind with
      | of r κ m => rw [τ_of, P_of k m, P_of k (τ_mem γ m), τ_of, h.eqv_P]
      | add _ _ a b => simp only [map_add, a, b])
    (fun k s x m => chainsOnVertices_ind _ _ m fun r κ m a => Submodule.subset_span ⟨r, _, a, (P_of k m).symm⟩)
    (fun k x => by
      induction x using Sys.Ch.ind' with
      | zero => simp
      | of r ne κ m => rw [P_of k m, P_of _ (by simpa using (mP k).sub r ne κ m), h.sq, Sys.of_zero]
      | add _ _ a b => simp [a, b])
    fun s b m => by
      obtain ⟨z, mem, e⟩ := pl.exists_sum hc m
      rw [e _ _ (by simp), Finsupp.sum, map_sum]
      exact Finset.sum_eq_zero fun x hx => by rw [map_zsmul, P_of 0 (mem x hx).2.2.2, inv b fun l => x.2 (s.map l)]; simp
  obtain ⟨η, hη⟩ : ∃ η : 𝓜 → B' → List (I × J) → (Z → R) → M, ∀ m f r κ, η m f r κ = push (Θ.of r (π m f κ)) := ⟨_, fun _ _ _ _ => rfl⟩
  have comb (r) (a : R) {x y} (hx : x ∈ Θ.sub r) (hy : y ∈ Θ.sub r) : push (Θ.of r (a • x + y)) = a • push (Θ.of r x) + push (Θ.of r y) := by
    rw [← algebraMap_smul (Cyc R q) a x, (Θ.isCo_of.lin r).comb _ hx hy, map_add, map_smul]; rfl
  have mem (m) {f r κ} (hf : f ∈ 𝒮) (k : κ ∈ Φ.sub r) := h.sub m f hf κ (sub.1 k).1 r
  have move (m) {f r κ} (hf : f ∈ 𝒮) (k : κ ∈ Φ.sub r) (γ : G × Γ) : η (γ.2 • m) (Ψ'.ρ γ.2 f) (r.map ((above Ψ 𝔉).act γ)) (ρ γ κ) = η m f r κ := by
    rw [hη, hη, h.eqv m f hf, ← h.valid.of_act γ (mem m hf k), h.act]; simp only [above, act]
  have co (m) {f} (hf : f ∈ 𝒮) : Φ.IsCo (η m f) := ⟨by simp [hη],
    fun r => .of_comb fun a x hx y hy => by simp only [hη, map_add, map_smul, comb r a (mem m hf hx) (mem m hf hy)],
    fun r κ _ n => by obtain rfl | ne := eq_or_ne κ 0; simp [hη]; rw [hη, Sys.of_null (h.null m f hf κ r (.inl (null.1 n ne))), map_zero],
    fun γ r κ k _ => by have := move m hf k (γ, 1); rwa [one_smul, h.base.ρ_one] at this⟩
  have βh (m) {f} (hf : f ∈ 𝒮) : IsHom (-D) (Φ.desc (η m f)) := (co m hf).isHom v (fun r κ _ => hη .. ▸ hom.deg (Sys.of_mem (by simp)))
    fun r _ κ k => by simp only [hη, hom.comm, h.valid.d_of (mem m hf k), map_cob]
  have βP (m) {f} (hf : f ∈ 𝒮) (k x) : Φ.desc (η m f) (Φ.map Φ id (P k) x) = Zeta.per R q k • Φ.desc (η m f) x := by
    induction x using Sys.Ch.ind' with
    | zero => simp
    | of r ne κ a => rw [P_of k a, (co m hf).desc_of a, (co m hf).desc_of (by simpa using (mP k).sub r ne κ a), hη, hη, h.per,
        (Θ.isCo_of.lin r).smul _ _ (mem m hf a), map_smul]
    | add _ _ a b => simp [a, b]
  have fin {f} (hf : f ∈ 𝒮) : ∃ T : Finset 𝓜, ∀ x : 𝓜 → _, (support fun m => Φ.desc (η m f) (x m)) ⊆ T := (h.fin f hf).imp fun T z x =>
    support_subset_iff'.2 fun m no => LinearMap.congr_fun (g := 0) (Sys.hom_ext fun r _ κ a => by simp [(co m hf).desc_of a, hη, z m no]) _
  have fi {f} (hf : f ∈ 𝒮) (x : 𝓜 → _) : (support fun m => Φ.desc (η m f) (x m)).Finite := (fin hf).elim fun T k => T.finite_toSet.subset (k x)
  have Co (k) : Ψ'.IsCo fun s f => ∑ᶠ m, Φ.desc (η m f) (H k s (δ m)) := by
    refine ⟨by simp [(loc k).nil], fun s => .of_comb fun a f hf g hg => ?_, fun s f hf n => ?_, fun γ s f hf hg => ?_⟩ <;> rw [h.const] at hf
    · rw [h.const] at hg
      rw [smul_finsum' a (fi hf _), ← finsum_add_distrib ((fi hf _).subset fun _ => right_ne_zero_of_smul) (fi hg _)]
      refine finsum_congr fun m => LinearMap.congr_fun (g := a • Φ.desc (η m f) + Φ.desc (η m g)) (Sys.hom_ext fun r _ κ b => ?_) _
      simp [(co m hf).desc_of b, (co m hg).desc_of b, (co m (add_mem (𝒮.smul_mem a hf) hg)).desc_of b, hη, comb r a (mem m hf b) (mem m hg b)]
    · refine finsum_eq_zero_of_forall_eq_zero fun m => chainsOnVertices_ind (Φ := Φ) _ ⊥ ((loc k).mem s _ (all _ _)) fun r κ b le => ?_
      obtain rfl | ne := eq_or_ne κ 0; simp
      obtain rfl | ne' := eq_or_ne r []; simp
      rw [(co m hf).desc_of b, hη, Sys.of_null (h.null m f hf κ r (.inr ⟨(sub.1 b).2 ne, h.base.null_anti (by simpa) (List.forall_mem_map.2 le) n⟩))]; simp
    · rw [h.const] at hg
      rw [← finsum_comp_equiv (MulAction.toPerm γ)]
      refine finsum_congr fun m => ?_
      rw [MulAction.toPerm_apply, hδ, act, (loc k).eqv γ s _ (all _ _)]
      induction H k s (δ m) using Sys.Ch.ind with
      | of r κ b => rw [τ_of, (co _ hg).desc_of (τ_mem γ b), (co m hf).desc_of b, move m hf b (1, γ)]
      | add _ _ a b => simp only [map_add, a, b]
  choose Hk hH using fun k => show ∃ F : Ψ'.Ch →ₗ[R] M, ∀ f ∈ 𝒮, ∀ s, F (Ψ'.of s f) = ∑ᶠ m, Φ.desc (η m f) (H k s (δ m)) from
    ⟨_, fun f hf s => (Co k).desc_of (h.const s ▸ hf)⟩
  refine ⟨⟨⟨fun x k => Hk k x, fun _ _ => funext fun k => (Hk k).map_add _ _⟩, fun a x => funext fun k => (Hk k).map_smul a x⟩,
    fun n x hx k _ => Sys.mem_of_deg (Hk k) (fun s f hf l => ?_) hx, fun x => funext fun i => ?_⟩
  · rw [h.const] at hf
    rw [hH k f hf]
    exact finsum_induction _ (zero_mem _) (fun _ _ => add_mem) fun m => by convert (βh m hf).deg ((loc k).deg s (δ m) (all _ _)) using 2; omega
  change (if i = 0 then T x else 0) - 0 = (-1 : ℤ) ^ i • d (Hk i x) + (if i = 0 then 0 else Zeta.per R q (i - 1)) • Hk (i - 1) x + Hk i (d x)
  rw [sub_zero]
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, ite_add_zero, a, b, smul_add]; abel
  | of s f hf =>
    rw [h.base.d_of hf, map_cob]
    rw [h.const] at hf
    have : T (Ψ'.of s f) = ∑ᶠ m, Φ.desc (η m f) (𝔉.pull D c ℓ Φ.of s (k (δ m))) := (val s f hf).trans (finsum_congr fun m => by
      rw [pl.map_pull hc (all _ _) _ (by simp)]
      exact pl.pull_congr hc (all _ _) fun r _ _ κ b => by rw [(co m hf).desc_of b, hη])
    obtain ⟨N, hN⟩ := fin hf
    simp only [this, hH _ f hf, finsum_eq_sum_of_support_subset _ (hN _), ArtinSoluble.Z.K.cob_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := congrArg (Φ.desc (η m f)) (eq i s (δ m) (all _ _))
    rw [map_add, map_zsmul, map_cob] at this
    rw [add_right_comm, (βh m hf).comm, this]
    split_ifs
    · simp [Φ]
    · simp [βP m hf]

end ArtinAllFields.Zeta.Pol
