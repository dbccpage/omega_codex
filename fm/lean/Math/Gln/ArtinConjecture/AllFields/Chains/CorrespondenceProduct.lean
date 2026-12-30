import Gln.ArtinConjecture.AllFields.Chains.ScalarSystem
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch.Box
open ArtinSoluble.Z.K (map_cob cob_mem cob_congr cob_add)
variable {R G G' Γ Γ' Δ Δ' I I' J J' L L' A A' B B' C E : Type} [CommRing R] [Group G] [Group G'] [Group Γ] [Group Γ'] [Group Δ] [Group Δ']
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
  [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]

def firstComponents (x : (I × I') × J × J') : I × J := (x.1.1, x.2.1)
def secondComponents (x : (I × I') × J × J') : I' × J' := (x.1.2, x.2.2)
def swap (x : (I × I') × J × J') : (I × J) × I' × J' := (firstComponents x, secondComponents x)
@[simp] theorem firstComponents_swap (x : (I × I') × J × J') : firstComponents (swap x) = x.1 := rfl
@[simp] theorem secondComponents_swap (x : (I × I') × J × J') : secondComponents (swap x) = x.2 := rfl

variable (Φ : Sys R (G × Γ) (I × J) A) (Φ' : Sys R (G' × Γ') (I' × J') A') (μ : A →ₗ[R] A' →ₗ[R] C) (ρ : Representation R ((G × G') × Γ × Γ') C)

def sys : Sys R ((G × G') × Γ × Γ') ((I × I') × J × J') C where
  act γ i := swap (Φ.act (firstComponents γ) (firstComponents i), Φ'.act (secondComponents γ) (secondComponents i))
  ρ γ := ρ γ
  sub r := .span R {x | ∃ a ∈ Φ.sub (r.map firstComponents), ∃ b ∈ Φ'.sub (r.map secondComponents), x = μ a b}
  null r := .span R {x | ∃ a ∈ Φ.sub (r.map firstComponents), ∃ b ∈ Φ'.sub (r.map secondComponents), (a ∈ Φ.null (r.map firstComponents) ∨ b ∈ Φ'.null (r.map secondComponents)) ∧ x = μ a b}

variable {Φ Φ' μ ρ}

theorem null_le (r) : (sys Φ Φ' μ ρ).null r ≤ (sys Φ Φ' μ ρ).sub r := Submodule.span_mono fun _ ⟨a, i, b, j, _, e⟩ => ⟨a, i, b, j, e⟩
theorem firstComponents_act (γ r) : (List.map ((sys Φ Φ' μ ρ).act γ) r).map firstComponents = (r.map firstComponents).map (Φ.act (firstComponents γ)) := by simp [sys]
theorem secondComponents_act (γ r) : (List.map ((sys Φ Φ' μ ρ).act γ) r).map secondComponents = (r.map secondComponents).map (Φ'.act (secondComponents γ)) := by simp [sys]

theorem span_mem {S : Submodule R C} {F : C → E} (l : LinOn S F) {s x} (m : x ∈ Submodule.span R s) (le : .span R s ≤ S) {T : Submodule R E}
    (h : ∀ x ∈ s, F x ∈ T) : F x ∈ T := by
  induction m using Submodule.span_induction with
  | mem x m => exact h x m
  | zero => simp [l.zero]
  | add x y a b i j => rw [l.add x (le a) y (le b)]; exact add_mem i j
  | smul r x a i => rw [l.smul r x (le a)]; exact T.smul_mem r i

theorem desc_eq {Ψ : Sys R Γ J B} {η} {F : Ψ.Ch →ₗ[R] C} (h : ∀ s, ∀ a ∈ Ψ.sub s, F (Ψ.of s a) = η s a) : Ψ.desc η = F := by
  have ex : ∃ F : Ψ.Ch →ₗ[R] C, ∀ s, ∀ a ∈ Ψ.sub s, F (Ψ.of s a) = η s a := ⟨F, h⟩
  exact Sys.hom_ext fun s _ a m => by rw [Sys.desc, dif_pos ex, ex.choose_spec s a m, h s a m]

theorem isPairing {ι Y Y' Y₂ : Type} [Fintype ι] [AddCommGroup Y] [Module R Y] [AddCommGroup Y'] [Module R Y'] [AddCommGroup Y₂] [Module R Y₂] {𝔉 : Fib G I}
    {𝔊 : Fib G' I'} {Ψ : Sys R Γ J B} {Ψ' : Sys R Γ' J' B'} {Θ : Sys R (Γ × Γ') (J × J') E} {τ τ' τ₂} {S : Submodule R Y} {S' : Submodule R Y'} {S₂ : Submodule R Y₂}
    {m : ι → _} {m' : ι → _} {m₂ : E → Y₂ →ₗ[R] C} (P : ∀ i, Sys.IsPairing (𝔉.tot Ψ.act τ S) Ψ Φ (m i)) (Q : ∀ i, Sys.IsPairing (𝔊.tot Ψ'.act τ' S') Ψ' Φ' (m' i))
    (ν : B →ₗ[R] B' →ₗ[R] E) (κ : Y →ₗ[R] Y' →ₗ[R] Y₂) (v₀ : ((𝔉.prod 𝔊).tot Θ.act τ₂ S₂).Valid) (w₂ : Θ.Valid) (V : (sys Φ Φ' μ ρ).Valid)
    (same : ((𝔉.prod 𝔊).tot Θ.act τ₂ S₂).act = (sys Φ Φ' μ ρ).act) (hρ : ∀ γ a b, ρ γ (μ a b) = μ (Φ.ρ (firstComponents γ) a) (Φ'.ρ (secondComponents γ) b))
    (hν : ∀ γ a b, Θ.ρ γ (ν a b) = ν (Ψ.ρ γ.1 a) (Ψ'.ρ γ.2 b)) (hκ : ∀ γ a b, τ₂ γ (κ a b) = κ (τ (firstComponents γ) a) (τ' (secondComponents γ) b)) (w : Ψ.Valid) (w' : Ψ'.Valid)
    (le : S₂ ≤ .span R {x | ∃ a ∈ S, ∃ b ∈ S', x = κ a b})
    (sub : ∀ s, Θ.sub s = .span R {x | ∃ a ∈ Ψ.sub (s.map Prod.fst), ∃ b ∈ Ψ'.sub (s.map Prod.snd), x = ν a b})
    (null : ∀ s, ∀ x ∈ Θ.sub s, x ∈ Θ.null s → x ∈ Submodule.span R {x | x ∈ Θ.sub s ∧ ∃ a ∈ Ψ.sub (s.map Prod.fst), ∃ b ∈ Ψ'.sub (s.map Prod.snd),
      (a ∈ Ψ.null (s.map Prod.fst) ∨ b ∈ Ψ'.null (s.map Prod.snd)) ∧ x = ν a b}) (lin : ∀ s, LinOn (Θ.sub s) m₂)
    (eq : ∀ {s s' a b}, a ∈ Ψ.sub s → b ∈ Ψ'.sub s' → ∀ x y, m₂ (ν a b) (κ x y) = ∑ i, μ (m i a x) (m' i b y)) :
    Sys.IsPairing ((𝔉.prod 𝔊).tot Θ.act τ₂ S₂) Θ (sys Φ Φ' μ ρ) m₂ := by
  have l (s x) : LinOn (Θ.sub s) (m₂ · x) := ⟨fun a i b j => by simp [(lin s).add a i b j], fun r a i => by simp [(lin s).smul r a i]⟩
  have ind {r x} (k : x ∈ ((𝔉.prod 𝔊).tot Θ.act τ₂ S₂).sub r) (F : Y₂ →ₗ[R] C) (T : Submodule R C)
      (h : ∀ a ∈ (𝔉.tot Ψ.act τ S).sub (r.map firstComponents), ∀ b ∈ (𝔊.tot Ψ'.act τ' S').sub (r.map secondComponents), F (κ a b) ∈ T) : F x ∈ T := by
    simp only [Fib.tot, Fib.prod_ok, List.map_map, comp_def, firstComponents, secondComponents] at h k
    split_ifs at k with o
    · rw [if_pos o.1, if_pos o.2] at h; exact span_mem ⟨by simp, by simp⟩ (le k) le_top fun _ ⟨a, i, b, j, e⟩ => e ▸ h a i b j
    · simp [show x = 0 from k]
  have ov {s : List (J × J')} {r : List ((I × I') × J × J')} (o : ∀ i ∈ r, i.2 ∈ s) : (∀ i ∈ r.map firstComponents, i.2 ∈ s.map Prod.fst) ∧ ∀ i ∈ r.map secondComponents, i.2 ∈ s.map Prod.snd := by
    constructor <;> exact List.forall_mem_map.2 fun i k => List.mem_map.2 ⟨_, o i k, rfl⟩
  refine ⟨v₀, w₂, V, same, fun _ _ => by rw [← same]; rfl, fun s _ => lin s, fun γ s _ f mf r x mx => ?_, fun s f r x mf n o mx => ?_, fun s f r x mf n o mx z => ?_⟩
  · refine sub_eq_zero.1 (span_mem (T := ⊥) (F := fun f => m₂ (Θ.ρ γ.2 f) (τ₂ γ x) - ρ γ (m₂ f x)) ⟨fun a i b j => ?_, fun r a i => ?_⟩ ((sub s).le mf) (sub s).ge ?_)
    · simp [(w₂.lin _).1, (lin s).add a i b j, (lin _).add _ (w₂.sub_act γ.2 s a i) _ (w₂.sub_act γ.2 s b j), add_sub_add_comm]
    · simp [(w₂.lin _).2, (lin s).smul r a i, (lin _).smul r _ (w₂.sub_act γ.2 s a i), smul_sub]
    rintro _ ⟨a, i, b, j, rfl⟩
    refine ind mx (m₂ _ ∘ₗ τ₂ γ - ρ γ ∘ₗ m₂ _) ⊥ fun x p y q => sub_eq_zero.2 ?_
    simp only [LinearMap.comp_apply, hν, hκ, eq i j, eq (w.sub_act _ _ a i) (w'.sub_act _ _ b j), map_sum, hρ]
    exact Finset.sum_congr rfl fun k _ => by rw [← (P k).eqv _ _ (by simpa) a i _ x p, ← (Q k).eqv _ _ (by simpa) b j _ y q]; rfl
  · refine span_mem (l s x) ((sub s).le mf) (sub s).ge ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    refine ind mx _ _ fun x p y q => ?_
    rw [eq i j]; exact sum_mem fun k _ => Submodule.subset_span ⟨_, (P k).sub i (by simpa) (ov o).1 p, _, (Q k).sub j (by simpa) (ov o).2 q, rfl⟩
  have key {a b} (i : a ∈ Ψ.sub (s.map Prod.fst)) (j : b ∈ Ψ'.sub (s.map Prod.snd))
      (z : (𝔉.prod 𝔊).bd (r.map Prod.fst) ∨ a ∈ Ψ.null (s.map Prod.fst) ∨ b ∈ Ψ'.null (s.map Prod.snd)) : m₂ (ν a b) x ∈ (sys Φ Φ' μ ρ).null r := by
    refine ind mx _ _ fun x p y q => ?_
    rw [eq i j]; refine sum_mem fun k _ => Submodule.subset_span ⟨_, (P k).sub i (by simpa) (ov o).1 p, _, (Q k).sub j (by simpa) (ov o).2 q,
      .imp ((P k).null i (by simpa) (ov o).1 p) ((Q k).null j (by simpa) (ov o).2 q) ?_, rfl⟩
    simp only [Fib.tot, Fib.prod_bd, List.map_map, comp_def, firstComponents, secondComponents] at z ⊢
    rcases z with (z | z) | z | z <;> simp [z]
  obtain z | z := z
  · dsimp only [Fib.tot] at z; split_ifs at z with bd
    · exact span_mem (l s x) ((sub s).le mf) (sub s).ge fun _ ⟨a, i, b, j, e⟩ => e ▸ key i j (.inl bd)
    · simp [show x = 0 from z]
  exact span_mem (l s x) (null s f mf z) (Submodule.span_le.2 fun _ => And.left) fun _ ⟨_, a, i, b, j, z, e⟩ => e ▸ key i j (.inr z)

variable (v : Φ.Valid) (v' : Φ'.Valid) (hρ : ∀ γ a b, ρ γ (μ a b) = μ (Φ.ρ (firstComponents γ) a) (Φ'.ρ (secondComponents γ) b))
include v v' hρ

theorem valid : (sys Φ Φ' μ ρ).Valid where
  act_one i := congrArg₂ (swap ⟨·, ·⟩) (v.act_one (firstComponents i)) (v'.act_one (secondComponents i))
  act_mul γ δ i := congrArg₂ (swap ⟨·, ·⟩) (v.act_mul (firstComponents γ) (firstComponents δ) (firstComponents i)) (v'.act_mul (secondComponents γ) (secondComponents δ) (secondComponents i))
  free γ i e := congrArg₂ (swap ⟨·, ·⟩) (v.free (firstComponents γ) _ (congrArg firstComponents e)) (v'.free (secondComponents γ) _ (congrArg secondComponents e))
  lin γ := (ρ γ).isLinear
  ρ_one := LinearMap.congr_fun ρ.map_one
  ρ_mul γ δ := LinearMap.congr_fun (ρ.map_mul γ δ)
  sub_anti t s n l := Submodule.span_mono fun _ ⟨a, i, b, j, e⟩ =>
    ⟨a, v.sub_anti (by simpa) (List.map_subset _ l) i, b, v'.sub_anti (by simpa) (List.map_subset _ l) j, e⟩
  null_anti t s n l := Submodule.span_mono fun _ ⟨a, i, b, j, z, e⟩ =>
    ⟨a, v.sub_anti (by simpa) (List.map_subset _ l) i, b, v'.sub_anti (by simpa) (List.map_subset _ l) j,
      z.imp (v.null_anti (by simpa) (List.map_subset _ l) ·) (v'.null_anti (by simpa) (List.map_subset _ l) ·), e⟩
  sub_act γ s x m := span_mem (F := ρ γ) ⟨by simp, by simp⟩ m le_top (by
    rintro _ ⟨a, i, b, j, rfl⟩; apply Submodule.subset_span; rw [firstComponents_act, secondComponents_act]
    exact ⟨_, v.sub_act _ _ a i, _, v'.sub_act _ _ b j, hρ ..⟩)
  null_act γ s x m := span_mem (F := ρ γ) ⟨by simp, by simp⟩ m le_top (by
    rintro _ ⟨a, i, b, j, z, rfl⟩; apply Submodule.subset_span; rw [firstComponents_act, secondComponents_act]
    exact ⟨_, v.sub_act _ _ a i, _, v'.sub_act _ _ b j, z.imp (v.null_act _ _ a) (v'.null_act _ _ b), hρ ..⟩)

theorem isCocycle {Ψ : Sys R Δ L B} {Ψ' : Sys R Δ' L' B'} {Θ : Sys R (Δ × Δ') (L × L') E} {q q' π π' g g' c c'} (h : Φ.IsCocycle Ψ q π g c)
    (h' : Φ'.IsCocycle Ψ' q' π' g' c') (nil : ∀ a, c [] a = 0) (w : Θ.Valid) (ν : B →ₗ[R] B' →ₗ[R] E)
    (act : ∀ γ, Θ.act γ = Prod.map (Ψ.act γ.1) (Ψ'.act γ.2)) (eqv : ∀ γ a b, Θ.ρ γ (ν a b) = ν (Ψ.ρ γ.1 a) (Ψ'.ρ γ.2 b))
    (sub : ∀ r, ∀ a ∈ Ψ.sub (List.map Prod.fst r), ∀ b ∈ Ψ'.sub (r.map Prod.snd),
      ν a b ∈ Θ.sub r ∧ (a ∈ Ψ.null (r.map Prod.fst) ∨ b ∈ Ψ'.null (r.map Prod.snd) → ν a b ∈ Θ.null r))
    {k : _ → C → E} (lin : ∀ s t, LinOn ((sys Φ Φ' μ ρ).sub s) (k t))
    (eq : ∀ {s s' a b}, a ∈ Φ.sub s → b ∈ Φ'.sub s' → ∀ t, k t (μ a b) = aw g' (fun t u => ν (c (t.map firstComponents) a) (c' (u.map secondComponents) b)) t) :
    (sys Φ Φ' μ ρ).IsCocycle Θ (fun γ => (q (firstComponents γ), q' (secondComponents γ))) (fun i => (π (firstComponents i), π' (secondComponents i))) (g + g') k := by
  replace sub (s : List ((I × I') × J × J')) := sub (s.map fun i => (π (firstComponents i), π' (secondComponents i)))
  have e (s : List ((I × I') × J × J')) : (s.map fun i => (π (firstComponents i), π' (secondComponents i))).map Prod.fst = (s.map firstComponents).map π ∧
    (s.map fun i => (π (firstComponents i), π' (secondComponents i))).map Prod.snd = (s.map secondComponents).map π' := by simp
  simp only [e] at sub
  have tk {s t : List ((I × I') × J × J')} (l : t ⊆ s) (n) := List.map_subset firstComponents (List.Subset.trans (t.take_subset n) l)
  have dr {s t : List ((I × I') × J × J')} (l : t ⊆ s) (n) := List.map_subset secondComponents (List.Subset.trans (t.drop_subset n) l)
  refine ⟨⟨fun γ i => by simp [sys, act, h.act, h'.act], fun t _ => lin t t, fun γ t l x m => ?_,
    fun s t u l x m => span_mem (lin s t) m le_rfl ?_, fun s t u l x _ m => span_mem (lin s t) m (null_le s) ?_⟩, fun s t u l x m => ?_⟩
  · have V := valid v v' hρ
    induction m using Submodule.span_induction with
    | zero => simp [(V.lin γ).map_zero, (lin t _).zero, (w.lin _).map_zero]
    | add x y a b i j => rw [(V.lin γ).1, (lin _ _).add _ (V.sub_act γ t x a) _ (V.sub_act γ t y b), i, j, (lin t t).add x a y b, (w.lin _).1]
    | smul r x a i => rw [(V.lin γ).2, (lin _ _).smul r _ (V.sub_act γ t x a), i, (lin t t).smul r x a, (w.lin _).2]
    | mem x m =>
      obtain ⟨a, i, b, j, rfl⟩ := m
      refine (congrArg _ (hρ γ a b)).trans ?_
      simp only [eq i j, eq (v.sub_act _ _ a i) (v'.sub_act _ _ b j), aw, List.length_map, ← List.map_take, ← List.map_drop, firstComponents_act, secondComponents_act, eqv]
      rw [h.eqv _ _ (by simp; omega) a (v.sub_anti (List.ne_nil_of_length_pos (by simp; omega)) (tk (List.Subset.refl _) _) i),
        h'.eqv _ _ (by simp; omega) b (v'.sub_anti (List.ne_nil_of_length_pos (by simp; omega)) (dr (List.Subset.refl _) _) j)]
  · rintro _ ⟨a, i, b, j, rfl⟩
    rw [eq i j]; exact (sub s _ (h.sub _ _ (tk u _) (by simp; omega) a i) _ (h'.sub _ _ (dr u _) (by simp; omega) b j)).1
  · rintro _ ⟨a, i, b, j, z, rfl⟩
    rw [eq i j]; exact (sub s _ (h.sub _ _ (tk u _) (by simp; omega) a i) _ (h'.sub _ _ (dr u _) (by simp; omega) b j)).2
      (z.imp (h.null _ _ (tk u _) (by simp; omega) a i) (h'.null _ _ (dr u _) (by simp; omega) b j))
  refine span_mem (F := fun x => cob (k · x) t) ⟨fun a i b j => by simp only [(lin s _).add a i b j, cob_add],
    fun r a i => by simp only [(lin s _).smul r a i]; exact (map_cob (DistribSMul.toAddMonoidHom E r) _ _).symm⟩ m le_rfl ?_
  rintro _ ⟨a, i, b, j, rfl⟩
  simp only [eq i j]
  rw [coboundary_alexanderWhitney₂ g' (by ext; simp [nil])]
  have e₁ (y) (t : List ((I × I') × J × J')) : cob (fun t => ν (c (t.map firstComponents) a) y) t = ν (cob (c · a) (t.map firstComponents)) y := by
    rw [ArtinSoluble.Z.K.cob_map]; exact (map_cob (ν.flip y) _ _).symm
  have e₂ (y) (t : List ((I × I') × J × J')) : cob (fun t => ν y (c' (t.map secondComponents) b)) t = ν y (cob (c' · b) (t.map secondComponents)) := by rw [ArtinSoluble.Z.K.cob_map, map_cob]
  simp only [aw, e₁, e₂]
  exact add_mem ((sub s _ (cob_mem fun r p n => h.sub _ r (List.Subset.trans p (tk u _)) (by simp at n; omega) a i) _
      (h'.sub _ _ (dr u _) (by simp; omega) b j)).2 (.inl (h.closed _ _ (tk u _) (by simp; omega) a i)))
    (zsmul_mem ((sub s _ (h.sub _ _ (tk u _) (by simp; omega) a i) _
      (cob_mem fun r p n => h'.sub _ r (List.Subset.trans p (dr u _)) (by simp at n; omega) b j)).2 (.inr (h'.closed _ _ (dr u _) (by simp; omega) b j))) _)

end ArtinAllFields.Ch.Box
