import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.TotalComplexInduction
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh CochainComplex HomComplex
variable {R G H ι : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] {Φ : RepCochainComplex R G ⥤ ArtinAllFields.OperatorCalculus.Cx R} {c : ℕ}

theorem exists_mod (I : Ideal R) : ∃ (F : RepCochainComplex R H ⥤ RepCochainComplex R H) (q : ∀ V, V ⟶ F.obj V), (∀ V a, Red I ((q V).f a).hom.toLinearMap) ∧
    ∀ V W (f : V ⟶ W), q V ≫ F.map f = f ≫ q W := by
  have ex : ∀ {V W : Rep.{0} R H} (f g : V ⟶ W), (∀ v, f.hom v = g.hom v) → f = g := fun f g h => by ext v; exact h v
  let F : Rep.{0} R H ⥤ Rep.{0} R H :=
    { obj V := .of (V.ρ.quotient (I • ⊤) fun g => Submodule.smul_top_le_comap_smul_top I _)
      map f := Rep.ofHom ⟨Submodule.mapQ _ _ f.hom.toLinearMap (Submodule.smul_top_le_comap_smul_top I _), fun g => LinearMap.ext <| by
        rintro ⟨v⟩; exact congrArg Submodule.Quotient.mk (Rep.hom_comm_apply f g v)⟩
      map_id _ := by ext; rfl
      map_comp _ _ := by ext; rfl }
  have : F.Additive := ⟨fun {V W f g} => ex _ _ fun v => by obtain ⟨v⟩ := v; rfl⟩
  exact ⟨onComplexes F, fun V => ⟨fun a => Rep.ofHom (ρ := (V.X a).ρ) ⟨Submodule.mkQ _, fun _ => rfl⟩, fun _ _ _ => rfl⟩,
    fun V a => ⟨Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩, fun _ _ _ => rfl⟩

theorem Nice.diagram (h : Nice Φ) (pos : c ≠ 0) (I I' : RepCochainComplex R H ⥤ RepCochainComplex R G) (B : ∀ π π' k a b, Submodule R ((I.obj π).X a ⟶ (standardResolutionTerm (I'.obj π') k).X b))
    (left : ∀ σ π π' (f : σ ⟶ π) k a b, ∀ φ ∈ B π π' k a b, (I.map f).f a ≫ φ ∈ B σ π' k a b)
    (right : ∀ σ π π' (f : π ⟶ π') k a b, ∀ φ ∈ B σ π k a b, φ ≫ ((onComplexes (std k)).map (I'.map f)).f b ∈ B σ π' k a b)
    {π π' : ι → RepCochainComplex R H} (q : ∀ a, π a ⟶ π' a) {le : ι → ι → Prop} (refl : ∀ a, le a a) {u : R} (kills : ∀ a b, le a b → Kills (c + 1) (B (π a) (π' b)) u)
    (τ : ∀ a, I.obj (π a) ⟶ standardResolutionTerm (I'.obj (π a)) (c + 1)) (nat : ∀ a b (f : π a ⟶ π b), I.map f ≫ τ b = τ a ≫ (onComplexes (std _)).map (I'.map f))
    (boundary₂ : ∀ a i, (τ a ≫ dC _ _).f i ∈ B _ _ _ i i) {o : ι} {γ : Cochain (Φ.obj (I.obj (π o))) (Φ.obj (I'.obj (π o))) c} (hγ : IsCapped Φ c γ)
    (scalar : ∀ φ, φ ≫ dC _ _ = 0 → ∃ (r : R) (β : _), ∀ i, (r • τ o - φ - β ≫ dC _ c).f i ∈ B _ _ _ i i) :
    ∃ t : ∀ a, Cochain (Φ.obj (I.obj (π a))) (Φ.obj (I'.obj (π' a))) c, (∀ a, δ c (c + 1) (t a) = 0) ∧
      (∀ a (T : Φ ⟶ Φ), h.Nat T.app → CochainHomotopic (T.app _ ◃ t a) (t a ▹ T.app _)) ∧
      (∀ a b f f', le a b → q a ≫ f' = f ≫ q b → CochainHomotopic (Φ.map (I.map f) ◃ t b) (t a ▹ Φ.map (I'.map f'))) ∧
      CochainHomotopic (t o) (u ^ (2 * c + 3) • (γ ▹ Φ.map (I'.map (q o)))) := by
  have C := fun W => (h.exists_caps W).some
  choose x hx using fun a => (kills a a (refl a)).exists_extends (φ := τ a ≫ (onComplexes (std _)).map (I'.map (q a))) fun i => by
    rw [Category.assoc, ← dC_naturality, ← Category.assoc]; exact right _ _ _ _ _ _ _ _ (boundary₂ a i)
  have z := fun a => (hx a).supp _ c.lt_add_one
  have post : ∀ {σ π π'} (f : π ⟶ π') {y}, y ∈ inside (B σ π) → totalPostcompose (I'.map f) y ∈ inside (B σ π') := fun f y m k n a b e => by
    simp only [totalPostcompose, LinearMap.coe_mk, AddHom.coe_mk, Cochain.comp_zero_cochain_v, Cochain.ofHom_v]; exact right _ _ _ _ _ _ _ _ (m k n a b e)
  have pre : ∀ {σ π π'} (f : σ ⟶ π) {y}, y ∈ inside (B π π') → totalPrecompose (I.map f) y ∈ inside (B σ π') := fun f y m k n a b e => by
    simp only [totalPrecompose, LinearMap.coe_mk, AddHom.coe_mk, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]; exact left _ _ _ _ _ _ _ _ (m k n a b e)
  obtain ⟨C₀, φ, r, cl, e, m⟩ : ∃ (C₀ : Caps Φ _) (φ : _) (r : R), φ ≫ dC _ _ = 0 ∧ CochainHomotopic γ (Φ.map φ ◃ C₀.c c) ∧ ∀ i, (r • τ o - φ).f i ∈ B _ _ _ i i := by
    obtain ⟨C₀, φ, _, cl, e⟩ := hγ
    obtain ⟨r, β, m⟩ := scalar φ cl
    refine ⟨C₀, φ + β ≫ dC _ c, r, by simp [cl, dC_comp_dC], (CochainHomotopic.of e).trans (.symm ?_), by rwa [← sub_sub]⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos
    have := h.additive
    exact .of (h := Φ.map β ◃ C₀.c c) (by rw [δ_ofHom_comp, C₀.succ, Φ.map_add, Cochain.ofHom_add, Cochain.add_comp, add_sub_cancel_left, pre_pre, Φ.map_comp])
  refine ⟨fun a => r • u ^ (c + 1) • h.cap (c + 1) (C _).c c (x a), fun a => ?_, fun a T n => ?_, fun a b f f' l e => ?_, ?_⟩
  · simp only [δ_smul, h.delta_cap_eq_cap_dT _ (z a) rfl, (hx a).closed, map_zero, smul_zero]
  · simp only [Cochain.comp_smul, Cochain.smul_comp]
    exact ((h.cap_op _ n (z a) (hx a).closed).smul _).smul _
  · simp only [Cochain.comp_smul, Cochain.smul_comp, ← h.cap_pre]
    refine .smul _ (.trans ?_ ((h.cap_post _ (C _) _ (z a) (hx a).closed).smul _))
    have m := post f' (hx a).mem
    have m' := pre f (hx b).mem
    rw [map_sub, post_strict, Linear.smul_comp, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, e] at m
    rw [map_sub, pre_strict, Linear.comp_smul, reassoc_of% nat, ← Functor.map_comp, ← Functor.map_comp] at m'
    exact (kills a b l).hm h _ ⟨by rw [dT_preT, (hx b).closed, map_zero], fun j l => by funext n; simp [totalPrecompose, (hx b).supp j l], m'⟩
      ⟨by rw [dT_postT, (hx a).closed, map_zero], fun j l => by funext n; simp [totalPostcompose, (hx a).supp j l], m⟩
  · refine .trans ?_ (((h.natural C₀ (C _) (.map (I'.map (q o))) cl).trans (e.post _).symm).smul _)
    have m := post (q o) (strict_mem m)
    rw [post_strict, Preadditive.sub_comp, map_sub] at m
    have cl : (φ ≫ (onComplexes (std _)).map (I'.map (q o))) ≫ dC _ _ = 0 := by rw [Category.assoc, ← dC_naturality, reassoc_of% cl, Limits.zero_comp]
    rw [← Φ.map_comp]
    generalize φ ≫ (onComplexes (std _)).map (I'.map (q o)) = ψ at m cl
    have := (kills o o (refl o)).hm h (C _) (φ := u ^ (c + 2) • ψ) (x := r • x o) (y := strict c (u ^ (c + 2) • ψ))
      ⟨by rw [map_smul, (hx o).closed, smul_zero], fun j l => by rw [Pi.smul_apply, (hx o).supp j l, smul_zero], by
        convert Submodule.add_mem _ (Submodule.smul_mem _ r (hx o).mem) (Submodule.smul_mem _ (u ^ (c + 2)) m) using 1
        simp only [Linear.smul_comp, map_smul]; module⟩
      ⟨by rw [dT_strict_eq_strict_succ, Linear.smul_comp, cl, smul_zero, map_zero], fun j l => funext fun n => strict_ne _ (by omega), by rw [sub_self]; exact zero_mem _⟩
    simp only [map_smul, h.cap_strict _ (Nat.le_add_right c 1)] at this
    convert this using 1 <;> module

theorem Nice.koszul (h : Nice Φ) [Fintype ι] [DecidableEq ι] {U V W : RepCochainComplex R G} (a : Finset ι → ι → R) (ψ : Finset ι → ∀ n, U ⟶ standardResolutionTerm V (n + 1))
    (rel : ∀ J n, ψ J n ≫ dC V _ = ∑ l ∈ Jᶜ, a J l • ψ (insert l J) (n + 1)) (top : ∀ n, ψ .univ n = 0) (q : V ⟶ W) (kill : ∀ l, a ∅ l • 𝟙 W = 0)
    (f : U ⟶ standardResolutionTerm W 0) (res : ψ ∅ 0 ≫ (onComplexes (std _)).map q = f ≫ dC W 0) : ∃ g : Finset ι → ∀ n : ℕ, Cochain (Φ.obj U) (Φ.obj V) n,
      (∀ J (n : ℕ), (-(-1) ^ n : R) • δ n (n + 1 : ℕ) (g J n) = ∑ l ∈ Jᶜ, a J l • g (insert l J) (n + 1)) ∧ (∀ n, g .univ n = 0) ∧
      (∀ J n, J.card + 1 = Fintype.card ι → IsCapped Φ n (g J n)) ∧ g ∅ 0 ▹ Φ.map q = .ofHom (Φ.map (f ≫ evC W)) := by
  obtain ⟨C⟩ := h.exists_caps V
  obtain ⟨C'⟩ := h.exists_caps W
  have := h.additive
  have := h.linear
  have key : ∀ J n {Z m} (z : Cochain _ Z m), Φ.map (ψ J n) ◃ Φ.map (dC V _) ◃ z = ∑ l ∈ Jᶜ, a J l • Φ.map (ψ (insert l J) (n + 1)) ◃ z := fun J n _ _ z => by
    rw [pre_pre, ← Φ.map_comp, rel]
    induction Jᶜ using Finset.cons_induction with
    | empty => simp
    | cons l s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Φ.map_add, Cochain.ofHom_add, Cochain.add_comp, ih, Φ.map_smul, ofHom_smul, Cochain.smul_comp]
  obtain ⟨s, s0, ss⟩ : ∃ s : ℕ → R, s 0 = 1 ∧ ∀ n, s (n + 1) = -(-1) ^ n * s n := ⟨fun n => Nat.rec 1 (fun n s => -(-1) ^ n * s) n, rfl, fun _ => rfl⟩
  refine ⟨fun J n => s n • Φ.map (ψ J n) ◃ C.c n, fun J n => ?_, by simp [top], fun J n e => ⟨C, s n • ψ J n, 0, ?_, by simp [ofHom_smul]⟩, ?_⟩
  · rw [δ_smul, δ_ofHom_comp, C.succ, key, smul_smul, ← ss, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  · rw [Linear.smul_comp, rel, Finset.sum_eq_zero fun l m => ?_, smul_zero]
    rw [Finset.eq_univ_of_card (insert l J) (by rwa [Finset.card_insert_of_notMem (Finset.mem_compl.1 m)]), top, smul_zero]
  · obtain ⟨H, z, e⟩ := h.compare C C' (.map q)
    have k : ∀ l {m} (z : Cochain (Φ.obj U) (Φ.obj W) m), a ∅ l • z = 0 := fun l _ z => by simpa [ofHom_smul] using congrArg (z ▹ Φ.map ·) (kill l)
    have := congrArg (Φ.map (ψ ∅ 0) ◃ ·) (e 0)
    beta_reduce at this ⊢
    rw [z, δ_zero, zero_add (_ ◃ H (0 + 1)), key, Finset.sum_eq_zero fun l _ => k l _, Cochain.comp_sub, sub_eq_zero] at this
    rw [s0, one_smul, pre_post, ← this, pre_pre, ← Φ.map_comp, res, Φ.map_comp, ← pre_pre, C'.zero, Φ.map_comp]
    exact (Cochain.ofHom_comp _ _).symm
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
