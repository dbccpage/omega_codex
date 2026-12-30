import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PadicKroneckerClass.Refinement
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n] (G : Config k n)

def Config.ad (γ : G.Γ) (x : n → Af k) : n → Af k := (G.ρ γ).val.map (algebraMap k _) *ᵥ x

structure Support where
  fits : G.Fits X
  Λ : Submodule (𝓞 k) (n → G.w₂.adicCompletion k)
  Λ_smul : ∀ γ, ∀ t ∈ Λ, (G.ρ γ).val.map (algebraMap k _) *ᵥ t ∈ Λ
  good : Smoothing.Good ⟨G.w₂, G.Y, Λ⟩ X
  Z : Set (n → Af k)
  fin : X.IsFin Z
  Z_smul : ∀ γ, ∀ x ∈ Z, G.ad γ x ∈ Z
  stable : Smoothing.Stable ⟨G.w₂, G.Y, Λ⟩ Z
  subset : ∀ x ∈ Z, (fun i => x i G.w₁) ∈ G.Z

variable {X G}

structure Support.IsCocycle (S : Support X G) {I N : Type} [MulAction G.Γ I] [AddCommGroup N] [Module ℂ N]
    (U : I → Set (n → Af k)) (ρ : Representation ℂ G.Γ N) (c : List I → N → (n → Af k) → ℂ_[p]) : Prop where
  free : ∀ (γ : G.Γ) (i : I), γ • i = i → γ = 1
  tube : ∀ i, X.IsTube (U i) ∧ 0 ∈ U i ∧ Disjoint (U i) S.Z ∧ Smoothing.Stable ⟨G.w₂, G.Y, S.Λ⟩ (U i)
  U_smul : ∀ γ i, ∀ x ∈ U i, G.ad γ x ∈ U (γ • i)
  cover : ∃ s : Finset I, S.Zᶜ ⊆ ⋃ i ∈ s, U i
  mem : ∀ s α, s.length = dim k n → c s α ∈ X.sec ⊤ (meet U s) ∧ X.HasSpec ⟨G.w₂, G.Y, S.Λ⟩ (meet U s) (c s α)
  linear : ∀ s, s.length = dim k n → ∀ x ∈ meet U s, ∀ (a : ℂ) α α', c s (a • α + α') x = X.ι a * c s α x + c s α' x
  smul : ∀ s, s.length = dim k n → ∀ x ∈ meet U s, ∀ (γ : G.Γ) α, c (s.map (γ • ·)) (ρ γ α) (G.ad γ x) = c s α x
  cocycle : ∀ s, s.length = dim k n + 1 → ∀ x ∈ meet U s, ∀ α, cob (fun t => c t α) s x = 0

section
open PadicKroneckerClass
variable {S : Support X G} {I N : Type} [MulAction G.Γ I] [AddCommGroup N] [Module ℂ N] {U : I → Set (n → Af k)}
  {ρ : Representation ℂ G.Γ N} {c : List I → N → (n → Af k) → ℂ_[p]}

theorem PadicKroneckerClass.eCov_of_isCocycle (h : S.IsCocycle U ρ c) : IsEquivariantTubeCover X ⟨G.w₂, G.Y, S.Λ⟩ U S.Z G := by
  refine ⟨⟨S.good, S.fin, S.stable, fun i => ⟨(h.tube i).1, (h.tube i).2.2.2⟩, h.cover⟩, fun i => (h.tube i).2.2.1, fun i => (h.tube i).2.1,
    h.U_smul, fun γ => congrArg₂ (Smoothing.mk G.w₂) ?_ (Submodule.ext fun t => ⟨fun m => ?_, S.Λ_smul γ t⟩)⟩
  · exact (image_subset_iff.2 (G.Y_smul γ)).antisymm fun y m => ⟨pm (G.ρ γ⁻¹).val y, G.Y_smul _ y m, show pm (G.ρ γ).val (pm _ y) = y by simp [← rightMatrixAction_mul]⟩
  · have : mp (G.ρ γ⁻¹).val (mp (G.ρ γ).val t) ∈ S.Λ := S.Λ_smul γ⁻¹ _ m
    simpa [← mp_mul] using this

theorem PadicKroneckerClass.IsEquivariantTubeCover.exists_univ {S Z} (C : IsEquivariantTubeCover X S U Z G) (hZ : ∀ γ, ∀ x ∈ Z, G.ad γ x ∈ Z) :
    ∃ (J : Type) (_ : MulAction G.Γ J) (W : J → _), IsEquivariantTubeCover X S W Z G ∧
    (∀ (γ : G.Γ) (j : J), γ • j = j → γ = 1) ∧ ∀ (I : Type) [MulAction G.Γ I] (U : I → _), IsEquivariantTubeCover X S U Z G →
      (∀ (γ : G.Γ) (i : I), γ • i = i → γ = 1) → ∃ f : I → J, (∀ (γ : G.Γ) i, f (γ • i) = γ • f i) ∧ U = fun i => W (f i) := by
  classical
  have ok (γ : G.Γ) {T} (h : ST X S T) : ST X S (mp (G.ρ γ).val ⁻¹' T) := by have := h.comap (inj_gl (G.ρ γ)); rwa [C.comap] at this
  obtain ⟨s, hs⟩ := C.cover
  refine ⟨Σ _ : {T // ST X S T ∧ Disjoint T Z ∧ 0 ∈ T}, G.Γ, inferInstance, fun j => mp (G.ρ j.2⁻¹).val ⁻¹' j.1.1,
    ⟨⟨C.good, C.fin, C.stable, fun j => ok _ j.1.2.1, s.image fun i => ⟨⟨U i, C.tube i, C.dis i, C.zero i⟩, 1⟩, ?_⟩,
      fun j => disjoint_left.2 fun x a b => disjoint_left.1 j.1.2.2.1 a (hZ _ x b), fun j => by simpa using j.1.2.2.2,
      fun γ ⟨T, δ⟩ x => by simp [← mp_mul, -coe_units_inv], C.comap⟩, fun γ ⟨T, δ⟩ => by simp, fun I _ U C free => ?_⟩
  · rw [Finset.set_biUnion_finset_image]; exact fun x m => by simpa using hs m
  obtain ⟨g, hg⟩ := exists_frame free
  exact ⟨fun i => ⟨⟨U ((g i)⁻¹ • i), C.tube _, C.dis _, C.zero _⟩, g i⟩, by simp [hg, mul_smul],
    funext fun i => Set.ext fun x => by simpa using (C.meet_smul (s := [i]) (x := x) (g i)⁻¹).symm⟩

theorem PadicKroneckerClass.exists_cut (h : S.IsCocycle U ρ c) (hd : dim k n ≠ 0) : ∃ b : List I → N →ₛₗ[X.ι] Fn k p n, Eqv (tw ρ) b ∧ b [] = 0 ∧
    (∀ s, b s ∈ Par X N (SheafSections₂ X ⟨G.w₂, G.Y, S.Λ⟩ (meet U s) ⊤) ∧ cob b s ∈ Par X N (FunctionsZeroModulo X (meet U s) 0)) ∧
    ∀ s α x, s.length = dim k n → x ∈ meet U s → b s α x = c s α x := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : List I → N →ₛₗ[X.ι] Fn k p n, ∀ s α x, b s α x = if s.length = dim k n ∧ x ∈ meet U s then c s α x else 0 := by
    refine ⟨fun s => ⟨⟨fun α x => if s.length = dim k n ∧ x ∈ meet U s then c s α x else 0, fun α β => ?_⟩, fun a α => ?_⟩, fun _ _ _ => rfl⟩
    all_goals ext x; by_cases m : s.length = dim k n ∧ x ∈ meet U s; swap; simp [m]
    · simpa [m] using h.linear s m.1 x m.2 1 α β
    · simpa [m, show c s 0 x = 0 by simpa using h.linear s m.1 x m.2 1 0 0] using h.linear s m.1 x m.2 a α 0
  have C := eCov_of_isCocycle h
  refine ⟨b, fun γ s => ?_, by ext; simp [hb, hd.symm], fun s => ⟨fun α => ?_, fun α => mem_small_zero_iff.2 fun x m => ?_⟩, by simp +contextual [hb]⟩
  · ext α x
    obtain ⟨y, rfl⟩ : ∃ y, mp (G.ρ γ).val y = x := ⟨mp (G.ρ γ⁻¹).val x, by simp [← mp_mul]⟩
    rw [tw_apply, show mp (G.ρ γ⁻¹).val (mp (G.ρ γ).val y) = y by simp [← mp_mul], hb, hb]
    exact if_ctx_congr (by rw [C.meet_smul, List.length_map]) (fun m => by rw [← h.smul s m.1 y m.2 γ, ρ.self_inv_apply]; rfl) fun _ => rfl
  · by_cases l : s.length = dim k n
    swap; rw [show b s α = 0 by ext; simp [hb, l]]; exact zero_mem _
    refine ⟨O.congr (O.of (h.mem s α l).1) fun x m => by simp [hb, l, m], fun ν kill x m =>
      (Finset.sum_congr rfl fun t ht => ?_).trans ((h.mem s α l).2 ν kill x m)⟩
    rw [hb, sub_eq_add_neg, if_pos ⟨l, (st_meet C.tube (l.trans_ne hd)).2 x m.1 (-t)
      ⟨fun i w m => neg_eq_zero.2 ((kill.1 t ht).1 i w m), S.Λ.neg_mem (kill.1 t ht).2⟩⟩]
  rw [cob_par, cob_apply]
  by_cases l : s.length = dim k n + 1
  · rw [← h.cocycle s l x m.1 α, cob_apply]
    exact cob_congr fun t le _ => by rw [hb, if_pos ⟨by omega, meet_anti le m.1⟩]
  · exact (cob_congr fun t _ _ => by rw [hb, if_neg fun h => l (by omega)]).trans cob_zero

theorem PadicKroneckerClass.exists_beta {b : List I → N →ₛₗ[X.ι] Fn k p n} {e : List G.V → N →ₛₗ[X.ι] Fn k p n} (hb : Eqv (tw ρ) b) (he : Eqv (tw ρ) e) (e0 : e [] = 0)
    {h : List G.V → Ch k p n I} (hh : Eqv (fun γ : G.Γ => cechChainPushforward (G.ρ γ).val (γ • ·)) h) (h0 : h [] = 0) {f g : G.V → I}
    (hf : ∀ (γ : G.Γ) v, f (γ • v) = γ • f v) (hg : ∀ (γ : G.Γ) v, g (γ • v) = γ • g v) (cyc : ∀ t α, cob (b · α) t 0 = 0) :
    ∃ β : List G.V → N →ₛₗ[X.ι] ℂ_[p], β [] = 0 ∧ (∀ (γ : G.Γ) s α, β (s.map (γ • ·)) (ρ γ α) = β s α) ∧ ∀ s α,
      (ev (s.map g) - cob h s : Ch k p n I) (b · α) = cob (e · α 0) s + b (s.map f) α 0 + cob (β · α) s := by
  obtain ⟨β, hβ⟩ : ∃ β : List G.V → N →ₛₗ[X.ι] ℂ_[p], ∀ s α, β s α = aw f (fun t u => b (t ++ u.map g) α 0) s - e s α 0 - h s (b · α) := by
    let b' : N →ₛₗ[X.ι] List I → Fn k p n := ⟨⟨fun α t => b t α, fun _ _ => funext fun t => map_add (b t) _ _⟩, fun _ _ => funext fun t => (b t).map_smulₛₗ _ _⟩
    refine ⟨fun s => (LinearMap.proj (R := ℂ_[p]) (φ := fun _ => ℂ_[p]) 0).comp (aw f (fun t u => b (t ++ u.map g)) s - e s) - (h s).comp b', fun s α => ?_⟩
    exact congrArg (· - e s α 0 - h s (b · α)) (map_alexanderWhitney₃ f (fun t u => b (t ++ u.map g)) s (.mk' (· α 0) fun _ _ => rfl))
  refine ⟨β, by ext; simp [hβ, aw, e0, h0], fun γ s α => ?_, fun s α => ?_⟩
  · have (t : List I) (u : List G.V) : t.map (γ • ·) ++ (u.map (γ • ·)).map g = (t ++ u.map g).map (γ • ·) := by simp [hg]
    rw [hβ, hβ, alexanderWhitney_map f _ s (g' := (γ • ·)) (hf γ), hh γ]
    simp only [this, cechChainPushforward_apply, hb γ, he γ]
    simp [← mp_mul]
  have : aw f (tot fun t u => b (t ++ u.map g) α 0) s = 0 := alexanderWhitney_mem (S := (⊥ : AddSubgroup ℂ_[p])) fun t _ u _ =>
    (tot_append (b · α 0) g t u).trans ((cob_apply (b · α) _ 0).symm.trans (cyc _ α))
  simp only [hβ, cob_sub, coboundary_alexanderWhitney, this, LinearMap.sub_apply, ev_apply, coboundary_cechChain_apply, List.nil_append, List.map_nil, List.append_nil]
  ring

end

open PadicKroneckerClass in
theorem Support.padic_class [Nonempty n] (S : Support X G) :
    ∃ μ : List G.V → _, (∀ s, X.IsResidue S.Z (μ s)) ∧ (∀ s, G.Bdry s → μ s = 0) ∧
      ∀ (I N : Type) [MulAction G.Γ I] [AddCommGroup N] [Module ℂ N] (U : I → _) (ρ : Representation ℂ G.Γ N) c,
        S.IsCocycle U ρ c → ∀ f : G.V → I, (∀ (γ : G.Γ) v, f (γ • v) = γ • f v) →
        ∃ β : List G.V → N →ₛₗ[X.ι] ℂ_[p], β [] = 0 ∧ (∀ (γ : G.Γ) s α, β (s.map (γ • ·)) (ρ γ α) = β s α) ∧
          ∀ α U₀ F a, X.IsTube U₀ → S.Z ⊆ U₀ → F ∈ X.sec ⊤ U₀ → (∀ i, a i ∈ X.sec ⊤ U₀) → X.IsParam S.Z a →
            HasSymbol (fun s => X.sec ⊤ (U₀ ∩ meet U s)) (fun s => X.core (U₀ ∩ meet U s)) (fun s => c s α) F a →
            ∀ s, s.length = dim k n → μ s F a = c (s.map f) α 0 + cob (fun t => β t α) s := by
  have zero : X.IsResidue S.Z 0 := by constructor <;> simp +contextual
  by_cases ex : ∃ (I : Type) (_ : MulAction G.Γ I) (U : I → _), IsEquivariantTubeCover X ⟨G.w₂, G.Y, S.Λ⟩ U S.Z G
  swap; exact ⟨0, fun _ => zero, fun _ _ => rfl, fun I N _ _ _ U ρ c h => (ex ⟨I, _, U, eCov_of_isCocycle h⟩).elim⟩
  obtain ⟨_, _, _, C₀⟩ := ex
  obtain ⟨J, _, W, C, free, univ⟩ := C₀.exists_univ S.Z_smul
  have hd : dim k n ≠ 0 := mul_ne_zero Fintype.card_ne_zero fun e => by
    rw [← X.card_Φ, Finset.card_eq_zero] at e
    simpa [e] using X.type (Classical.arbitrary _)
  obtain ⟨g, hg⟩ : ∃ g : G.V → J, ∀ (γ : G.Γ) v, g (γ • v) = γ • g v := by
    obtain ⟨s, hs⟩ := C.cover
    obtain ⟨j, -⟩ := mem_iUnion₂.1 (@hs 0 fun h => G.Z_zero (S.subset 0 h))
    exact (exists_frame G.free).elim fun g h => ⟨(g · • j), by simp [h, mul_smul]⟩
  obtain ⟨h, eh, h0, hz⟩ := C.exists_cycle rfl S.subset g hg
  choose! L loc glob using fun s l => C.exists_loc hd ((complex_eq_chain_of_ne_zero hd).le (hz s l).1) (hz s l).2.1
  choose! μ res val using fun s l => C.exists_residue C.dis (loc s l)
  have := Classical.decPred G.Bdry
  refine ⟨fun s => if s.length = dim k n ∧ ¬ G.Bdry s then μ s else 0, fun s => by dsimp only; split_ifs with l; exacts [res s l.1, zero],
    fun s b => if_neg (·.2 b), fun I N _ _ _ U ρ c hc f hf => ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := univ I U (eCov_of_isCocycle hc) hc.free
  obtain ⟨c', ec, c0, mem, same⟩ := exists_cut hc hd
  obtain ⟨b, e, eb, ee, b0, e0, H⟩ := C.exists_ext (eCov_of_isCocycle hc) hφ free ec c0 mem
  choose b₁ b₂ e₁ e₂ using H
  obtain ⟨β, β0, eβ, hβ⟩ := exists_beta (e := fun s => e (s.map f)) (f := φ ∘ f) eb (fun γ s => by simp [← ee γ, Function.comp_def, hf]) e0 eh h0
    (by simp [hf, hφ]) hg fun t α => mem_small_zero_iff.1 (b₂ α t) 0 ⟨fun i _ => C.zero i, fun _ _ _ => rfl⟩
  refine ⟨β, β0, eβ, fun α U₀ F a t₀ l₀ hF _ pa sym s l => ?_⟩
  have := hβ s α
  rw [← cob_map f (e · α 0), e₂ α _ 0 ⟨fun i _ => C.zero _, fun _ _ _ => rfl⟩, List.map_map, sub_add_cancel,
    same _ α 0 (by simpa) fun i _ => C.zero _] at this
  dsimp only
  rw [← this]
  by_cases bdry : G.Bdry s
  · obtain ⟨y, hy, null⟩ := (hz s l).2.2 bdry
    rw [if_neg (·.2 bdry), sub_eq_zero.1 ((LinearMap.sub_apply _ _ _).symm.trans (null (b · α) (by simp [b0]) (b₁ α))), eq_comm]
    simpa using Chain.bound hy (c := cob (b · α)) fun t _ => ⟨(SheafSections₂.cob (b₁ α) t).1, b₂ α t⟩
  obtain ⟨T, le, st, lT, t, inv, eq⟩ := val s l U₀ F a t₀ l₀ hF pa
  rw [if_pos ⟨l, bdry⟩, eq, ← glob s l (b · α) (fun t _ => b₁ α t) (b₂ α)]
  exact ((loc s l T st lT).of_symbol φ (eCov_of_isCocycle hc).toCov C.tube C.dis st le hF inv (b₁ α) (b₂ α) (e₁ α)
    (fun u l x m => by rw [e₂ α u x m, same u α x l m.1]) sym).symm

end ArtinSoluble.Z.K
