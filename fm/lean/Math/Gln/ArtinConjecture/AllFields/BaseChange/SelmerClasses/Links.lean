import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Main
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Jet
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {𝔭 : Ideal S.Λ} {Ω ι : Type} [Field Ω] [Fintype ι]
  {f : ι → F.G → ℤ_[p]} {ψ : F.G → ZMod p}
open AuxiliaryPrimeTowers

theorem AuxiliaryPrimeTowers.trace_ne [CharP Ω p] {x : S.Λ →+* Ω} {g} (h : chi x g ≠ 1) (k) (hk : k > 0) : (chi x g + chi x g⁻¹) ^ p ^ k ≠ chi x g + chi x g⁻¹ := fun e => by
  rw [add_pow_char_pow] at e
  obtain ⟨m, hm⟩ : ∃ m, p ^ k = m + 2 := Nat.exists_eq_add_of_le' (Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt)
  rw [hm] at e
  have ne (m : ℕ) := sub_ne_zero.2 (mt (chi_eq_one_of_pow (m := m + 1) m.succ_ne_zero) h)
  exact mul_ne_zero (ne m) (ne (m + 2)) (by
    linear_combination chi x g ^ (m + 2) * e - pow_mul_pow_eq_one (m + 2) (chi_inv x g) + chi x g ^ (m + 1) * chi_inv x g)

theorem exists_form (hS : S.HasSplitArtinAndInjectiveUnits) (x : S.Λ →+* Ω) (h𝔭 : IsSimple S (RingHom.ker x)) (hf : IsJet S f) (h0 : ∀ i, x (S.zetaMul (f i)) = 0) :
    ∃ ω, IsForm S x f ω := by
  have : CharP Ω p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using h𝔭.p_mem)
  obtain ⟨y, hy⟩ : ∃ y, chi x y ≠ 1 := not_forall.1 fun k => h𝔭.free _ (strict_ne S).some_mem.1 (collides_ker.2 fun g _ => k g)
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by simp, Subsingleton.elim _ _, ⟨_, trace_ne hy, fun h m => ⟨h, m, Subsingleton.elim _ _⟩⟩, fun _ _ _ =>
      ⟨.refl _ _, fun _ _ => Subsingleton.elim _ _, by intros; apply Subsingleton.elim⟩⟩
  obtain ⟨R, _, _, _, _, X, L, cen, hL, u, hu, fin, sp⟩ := hf.exists_point x
  obtain ⟨ω, add, ⟨h₀, m₀, u₀⟩, sc, lev⟩ := exists_corner hS X
    (L.map_eq_zero_iff.1 ((hL _).trans (funext fun i => (zetaMul_eq x (hf.fn i)).symm.trans (h0 i)))) (cen ▸ h𝔭)
  replace sc g := sc (S.toCl g)
  simp only [Pt.coe_chr, ← map_inv S.toCl, ← chi_apply, hu] at sc
  obtain ⟨y, hy, uy⟩ : ∃ y, chi x y ≠ 1 ∧ u y = 1 :=
    let ⟨m, m0, e⟩ := (fin y).exists_pow_eq_one; ⟨y ^ m, by rw [map_pow, map_pow]; exact ⟨mt (chi_eq_one_of_pow m0.ne') hy, e⟩⟩
  have uy' : u y⁻¹ = 1 := by simpa [uy] using AuxiliaryPrimeTowers.mul_inv u y
  refine ⟨fun h => L (ω h), fun h a h' b => by rw [add h a h' b, map_add], eq_top_iff.2 fun v _ => ?_, ⟨_, trace_ne hy, fun h m =>
    (sc y h m).imp fun h' k => ⟨k.1, by rw [k.2, uy, uy', ← add_smul, smul_one_mul, map_smul]⟩⟩, fun T le s => ?_⟩
  · obtain ⟨r, e⟩ := u₀.dvd (a := L.symm v)
    rw [L.symm_apply_eq.1 e, mul_comm]
    let W := (Submodule.span Ω ((fun h => L (ω h)) '' comm₂ S)).comap (L.toLinearMap ∘ₗ .mulRight Ω (ω h₀))
    have m g : chi x g • u g + chi x g⁻¹ • u g⁻¹ ∈ W := Submodule.subset_span ((sc g h₀ m₀).imp fun _ k => ⟨k.1, congrArg L k.2⟩)
    refine (Submodule.span_le (p := W)).2 (Set.range_subset_iff.2 fun g => (W.smul_mem_iff
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hy) (unit_add_one x y).ne_zero) (left_ne_zero_of_mul_eq_one (chi_inv x g)))).1 ?_) (sp r)
    convert sub_mem (W.smul_mem (chi x y) (m (g * y))) (m g) using 1
    simp only [mul_inv_rev, map_mul, uy, uy', mul_one, one_mul]
    linear_combination (norm := module) (-chi x g⁻¹ * chi_inv x y) • u g⁻¹
  obtain ⟨_, ⟨m, rfl⟩, k1, k2⟩ := lev T le (cen ▸ s)
  have j {η} (h : η ∈ T.homs ℤ_[p]) : jet T (x.comp (down le)) f η = L (X (down le (T.zetaMul η))) := by
    rw [hL]; ext i; rw [← dv_comp_down x le (hf.fn i), dv_zetaMul_eq_zetaMul_mul _ ((hf.fn i).mono le) (dir_hom h).fn, jet]
  refine ⟨L.symm.trans ((DistribMulAction.toLinearEquiv Ω R m).trans L), fun η h => ?_, fun h q q' η P a b => ?_⟩
  · rw [j (S.homs_mono le h), k1 η (dir_hom h), show jet S x f η = L (X (S.zetaMul η)) by rw [hL]; ext i; rw [dv_zetaMul_eq_zetaMul_mul _ (hf.fn i) (dir_hom h).fn, jet]]
    simp [Units.smul_def]
  · rw [j (PairIn.hom ⟨q, q', P, a, b⟩ le), k2 h q q' η P a b]; simp [Units.smul_def]

theorem IsForm.infinite {ι : Type} [CharP Ω p] {x : S.Λ →+* Ω} {f : ι → _} {ω} (H : IsForm S x f ω) {l : Module.Dual Ω (ι → Ω)} (hl : l ≠ 0) :
    (Set.range fun h : comm₂ S => l (ω h)).Infinite := by
  obtain ⟨h, m, ne⟩ : ∃ h ∈ comm₂ S, l (ω h) ≠ 0 := by contrapose! hl; exact LinearMap.ext_on H.span (Set.forall_mem_image.2 hl)
  obtain ⟨β, tr, sc⟩ := H.scale
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => β ^ p ^ k * l (ω h)) (.of_lt_imp_ne fun a b lt e => tr (b - a) (by omega) ?_) fun k => ?_
  · exact (iterateFrobenius Ω p a).injective (by simp only [iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel lt.le, mul_right_cancel₀ ne e])
  induction p ^ k with
  | zero => exact ⟨⟨h, m⟩, by simp⟩
  | succ n ih =>
    obtain ⟨a, e⟩ := ih
    obtain ⟨b, m, e'⟩ := sc a a.2
    exact ⟨⟨b, m⟩, by simp only [e', map_smul, e, smul_eq_mul]; ring⟩

theorem exists_avoid {σ : Type} [Finite σ] {Ω ι : σ → Type} [∀ s, Field (Ω s)] [∀ s, CharP (Ω s) p] {x : ∀ s, S.Λ →+* Ω s}
    {f : ∀ s, ι s → F.G → ℤ_[p]} {ω : ∀ s, F.G → ι s → Ω s} (h : ∀ s, IsForm S (x s) (f s) (ω s))
    (l : ∀ s, Module.Dual (Ω s) (ι s → Ω s)) (hl : ∀ s, l s ≠ 0) (c : ∀ s, Ω s) : ∃ h ∈ comm₂ S, ∀ s, l s (ω s h) ≠ c s := by
  have := Fintype.ofFinite σ
  let φ s : comm₂ S →* Multiplicative (Ω s) := .mk' (fun a => .ofAdd (l s (ω s a))) fun a b => by rw [Subgroup.coe_mul, (h s).add a a.2 b b.2, map_add]; rfl
  by_contra! k
  obtain ⟨s, -, fi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (s := .univ) (H := fun s => (φ s).ker) (g := fun s => Function.invFun (φ s) (.ofAdd (c s)))
    (Set.eq_univ_of_forall fun a => Set.mem_iUnion₂.2 <| (k a a.2).imp fun s e => ⟨Finset.mem_univ s, (mem_leftCoset_iff _).2
      ((φ s).eq_iff.1 (Eq.trans (by exact e) (Function.invFun_eq (f := φ s) ⟨a, e⟩).symm))⟩)
  exact (h s).infinite (hl s) (Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (φ s)).toEquiv)

theorem IsForm.exists_finite {x : S.Λ →+* Ω} {ω} (H : IsForm S x f ω) : ∃ (σ : Type) (_ : Finite σ) (h : σ → F.G) (β : Ω), (∀ s, h s ∈ comm₂ S) ∧
    (∀ k > 0, β ^ p ^ k ≠ β) ∧ ∀ T (le : S ≤ T), Spares S T (RingHom.ker x) → ∀ η : σ → _, (∀ s, PairIn S T (h s) (η s)) → ∀ c ≠ 0,
      ∃ s s', c ⬝ᵥ jet T (x.comp (down le)) f (η s) ≠ 0 ∧ jet T (x.comp (down le)) f (η s') = β • jet T (x.comp (down le)) f (η s) := by
  obtain ⟨B, sub, sp, li⟩ := exists_linearIndependent Ω (ω '' comm₂ S)
  have := li.finite
  obtain ⟨β, tr, sc⟩ := H.scale
  choose h m e using fun b : B => sub b.2
  choose h' m' e' using fun b => sc _ (m b)
  refine ⟨B ⊕ B, inferInstance, Sum.elim h h', β, Sum.rec m m', tr, fun T le s η P c c0 => ?_⟩
  obtain ⟨M, -, k⟩ := H.level T le s
  choose q q' P a b using P
  simp only [k _ _ _ _ (P _) (a _) (b _)]
  obtain ⟨b, hb, ne⟩ : ∃ b ∈ B, c ⬝ᵥ M b ≠ 0 := by
    contrapose! c0
    exact dotProduct_eq_zero _ (M.surjective.forall.2 (LinearMap.congr_fun (LinearMap.ext_on (f := dotProductBilin Ω Ω c ∘ₗ M.toLinearMap) (g := 0) (sp.trans H.span) c0)))
  exact ⟨.inl ⟨b, hb⟩, .inr ⟨b, hb⟩, by simpa [e], by simp [e']⟩

theorem IsJet.zero_down [CharP Ω p] (hf : IsJet S f) {x : S.Λ →+* Ω} {le : S ≤ T} (s : Spares S T (RingHom.ker x))
    (h : ∀ i, x (down le (T.zetaMul (f i))) = 0) (i) : x (S.zetaMul (f i)) = 0 := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨R, _, _, _, _, X, L, cen, hL, -⟩ := hf.exists_point x
  obtain ⟨e, ne, he⟩ := (cen ▸ s).euler inferInstance le
  have := L.map_eq_zero_iff.1 ((hL _).trans (funext fun i => (zetaMul_down x le (hf.fn i)).symm.trans (h i)))
  rw [he, map_mul, (IsLocalRing.notMem_maximalIdeal.1 ne).mul_right_eq_zero, ← L.map_eq_zero_iff, hL] at this
  exact (zetaMul_eq x (hf.fn i)).trans (congrFun this i)

theorem exists_level_card_lt_height (hS : S.Full) (h𝔭 : IsSimple S 𝔭) (hf : IsJet S f) :
    HoldsAtLargerLevel S fun T h => ∀ V (hV : T ≤ V), Spares S V 𝔭 → ∀ 𝔮 ≤ 𝔭.comap (down (h.trans hV)), 𝔮.IsPrime → (p : V.Λ) ∈ 𝔮 →
      (∀ i, V.zetaMul (f i) ∈ 𝔮) → Fintype.card ι < 𝔮.height := by
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 h𝔭.prime h𝔭.p_mem
  by_cases h0 : ∀ i, x (S.zetaMul (f i)) = 0
  swap; exact .of_self fun V le s 𝔮 l _ _ k => (h0 (hf.zero_down s fun i => l (k i))).elim
  obtain ⟨σ, _, h, β, m, -, k⟩ := (exists_form (hypU_of_full hS) x h𝔭 hf h0).choose_spec.exists_finite
  refine (exists_level_pairIn m).mono Filter.univ_mem fun T le _ ⟨η, P⟩ V le' s 𝔮 l _ hp z =>
    lt_height (x := x.comp (down (le.trans le'))) (fun c hc => congrFun (by_contra fun c0 : c ≠ 0 => ?_)) l hp z
  obtain ⟨a, -, ne, -⟩ := k V (le.trans le') s η (fun s => (P s).mono le') c c0
  have m := T.homs_mono le' ((P a).hom le)
  exact ne (by simpa only [dv_zetaMul_eq_zetaMul_mul _ (dir_hom m).fn ((hf.fn _).mono (le.trans le')), mul_comm (η a), dotProduct, jet] using hc _ m)

theorem exists_smoothOn (hS : S.HasSplitArtinAndInjectiveUnits) (h𝔭 : IsSimple S 𝔭) (h' : S.zeta' ∈ 𝔭) : ∃ H : Set F.G, H.Finite ∧ H ⊆ comm₂ S ∧
    ∀ T (le : S ≤ T) (𝓔 : Set _), Spares S T 𝔭 → (∀ h ∈ H, ∃ η ∈ 𝓔, PairIn S T h η) → SmoothOn T (𝔭.comap (down le)) 𝓔 := by
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 h𝔭.prime h𝔭.p_mem
  obtain ⟨σ, _, h, β, m, tr, k⟩ := (exists_form hS x h𝔭 (isJet_link S)
    (Fin.forall_fin_two.2 ⟨(congrArg x zetaMul_one).trans h𝔭.zeta_mem, h'⟩)).choose_spec.exists_finite
  refine ⟨_, Set.finite_range h, Set.range_subset_iff.2 m, fun T le 𝓔 s P a b c H => by_contra fun ne => ?_⟩
  choose η i P using Set.forall_mem_range.1 P
  specialize k T le s η P
  rw [RingHom.comap_ker] at ne H
  generalize x.comp (down le) = y at *
  obtain ⟨s, s', k1, k2⟩ := k ![y a, y b] (by simpa using ne)
  have v s : ∃ n : ℤ, ![y a, y b] ⬝ᵥ jet T y ![1, F.dε] (η s) = -(y c * n) := (H _ (i s)).imp fun n e => by simpa [dotProduct, jet, eq_neg_iff_add_eq_zero] using e
  obtain ⟨n, e⟩ := v s
  obtain ⟨n', e'⟩ := v s'
  rw [k2, dotProduct_smul, e, smul_eq_mul] at e'
  rw [e, neg_ne_zero, mul_ne_zero_iff] at k1
  have : β = n' / n := eq_div_of_mul_eq k1.2 (mul_left_cancel₀ k1.1 (by linear_combination -e'))
  exact tr 1 one_pos (by rw [this, ← iterateFrobenius_def, map_div₀, map_intCast, map_intCast])

theorem exists_level_isLink (hS : S.Full) (h𝔭 : IsSimple S 𝔭) (h : S.zeta' ∈ 𝔭) : HoldsAtLargerLevel S fun T h => T.IsLink (𝔭.comap (down h)) := by
  obtain ⟨H, fin, sub, k⟩ := exists_smoothOn (hypU_of_full hS) h𝔭 h
  have := fin.to_subtype
  exact (exists_level_pairIn fun h : H => sub h.2).mono (plain (exists_deep hS) h𝔭.1).fresh fun T le s ⟨η, P⟩ =>
    isLink_iff.2 ⟨isZero_up h𝔭.1 le s, (zetaMul_mem_down h𝔭.1 le s dir_dε).2 h, k T le _ s fun h m => ⟨_, (P ⟨h, m⟩).hom le, P ⟨h, m⟩⟩⟩

theorem exists_level_transcendental_slope (hS : S.Full) (h𝔭 : IsSimple S 𝔭) :
    HoldsAtLargerLevel S fun T h => ∀ V (hV : T ≤ V), Spares S V 𝔭 → ∃ η ∈ V.homs ℤ_[p], ∃ η' ∈ V.homs ℤ_[p], ∀ k > 0,
      V.zetaMul η * V.zetaMul η' ^ p ^ k - V.zetaMul η' * V.zetaMul η ^ p ^ k ∉ 𝔭.comap (down (h.trans hV)) := by
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 h𝔭.prime h𝔭.p_mem
  obtain ⟨σ, _, h, β, m, tr, k⟩ := (exists_form (hypU_of_full hS) x h𝔭 (isJet_dir (η := ![]) nofun linearIndependent_empty_type)
    (Fin.forall_fin_one.2 ((congrArg x zetaMul_one).trans h𝔭.zeta_mem))).choose_spec.exists_finite
  refine (exists_level_pairIn m).mono Filter.univ_mem fun T le _ ⟨η, P⟩ V le' s => ?_
  obtain ⟨a, b, ne, e⟩ := k V (le.trans le') s η (fun s => (P s).mono le') 1 one_ne_zero
  refine ⟨_, T.homs_mono le' ((P a).hom le), _, T.homs_mono le' ((P b).hom le), fun n hn z => tr n hn ?_⟩
  rw [RingHom.comap_ker] at z
  generalize x.comp (down (le.trans le')) = y at *
  replace ne : y (V.zetaMul (η a)) ≠ 0 := by simpa [dotProduct, jet] using ne
  replace e : y (V.zetaMul (η b)) = β * y (V.zetaMul (η a)) := by simpa [jet] using congrFun e 0
  simp only [RingHom.mem_ker, map_sub, map_mul, map_pow, e] at z
  exact mul_left_cancel₀ (pow_ne_zero (p ^ n + 1) ne) (by linear_combination z)

theorem AuxiliaryPrimeTowers.unr_tors (hψ : ψ ∈ S.homs (ZMod p)) {w} (u : UnitsAndCharacters.Unr ψ w) (g : F.G) (hg : ↑g ∈ w.D) (o : IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g)) : ψ g = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, m0, e⟩ := o.exists_pow_eq_one
  obtain ⟨φ, hφ⟩ := w.exists_isFrob F.K
  lift φ to F.G using hφ.mem
  obtain ⟨v, z, uv, one⟩ := UnitsAndCharacters.exists_unr (p ^ m) hφ
  let V : ↥(w.D ⊓ F.G) →* Multiplicative (ZMod (p ^ m)) := .mk' (fun g => .ofAdd (v (Tate.toK g))) fun a b => z.2 (Tate.toK a) (Tate.toK b) a.2.1 b.2.1
  rw [cl_of_mem (K := w.D ⊓ F.G) ⟨hg, g.2⟩, ← map_pow] at e
  have : m • v g = 0 := (map_pow V _ m).symm.trans (Subgroup.mem_sInf.1 ((QuotientGroup.eq_one_iff (N := clKer (w.D ⊓ F.G) Set.univ) _).1 e) V.ker
    ⟨(isOpen_discrete {0}).preimage (UnitsAndCharacters.continuous_of_smooth z.1), Abelianization.commutator_subset_ker V,
      ⟨m, fun a => (map_pow V _ _).trans (ZModModule.char_nsmul_eq_zero (p ^ m) (V a).toAdd)⟩, by simp⟩)
  rw [UnitsAndCharacters.unr_ext hφ (UnitsAndCharacters.mem_Z1_of_continuous_of_cocycle ((S.mem_homs_zmod.1 hψ).2.1.comp (continuous_inclusion (inf_le_right : w.D ⊓ F.G ≤ _))) fun a b _ _ => hψ.1 a b)
    (UnitsAndCharacters.cast_mem_tr (ZMod.castHom (dvd_pow_self p m0.ne') (ZMod p)) z) u (fun g h => by simp only [uv g h, map_zero]) (by rw [one, map_one]) g hg]
  refine mul_eq_zero_of_right _ ?_
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (v g)
  simp only [← hn, map_natCast, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at this ⊢
  exact by_contra fun k => (Nat.lt_pow_self hp.one_lt).not_ge (Nat.le_of_dvd m0 (hp.prime.pow_dvd_of_dvd_mul_right m k this))

theorem step_lift (hS : S.Full) (h : F.IsStep F' ψ) (hψ : ψ ∈ S.homs (ZMod p)) :
    (∃ η ∈ S.homs ℤ_[p], bar η = ψ) ∧ ∃ g, F.ε g = 1 ∧ ψ g ≠ 0 := by
  refine ⟨UnitsAndCharacters.exists_lift hS hψ fun w _ n => (h.ram w).elim (h.torsion w) fun k => unr_tors hψ fun g hg => (h.ker g).1 (k.resolve_left n ⟨hg, g.2⟩), ?_⟩
  by_contra! k
  obtain ⟨c, rfl⟩ := eq_smul_σ h.map_mul k S
  obtain ⟨g, -, a, b⟩ := h.witness _ (E.P_subset E.P_nonempty.some_mem)
  exact h.ne_zero (smul_eq_zero_of_left ((mul_eq_zero.1 b).resolve_right a) _)

theorem AuxiliaryPrimeTowers.full (h : F.F1) (l : S.L1) : S.Full := ⟨E.P_nonempty.imp fun w m => ⟨m, h w (E.P_subset m)⟩, E.nonempty_Pbar.imp fun w m => ⟨m, h w m.1⟩, l⟩

theorem AuxiliaryPrimeTowers.height_link (h : Minimal S.IsLink 𝔭) : 𝔭.height ≤ 3 := by
  classical
  have i {𝔮 : Ideal S.Λ} : Ideal.span ↑({(p : S.Λ), S.zeta, S.zeta'} : Finset _) ≤ 𝔮 ↔ (p : S.Λ) ∈ 𝔮 ∧ S.zeta ∈ 𝔮 ∧ S.zeta' ∈ 𝔮 := by
    simp [Ideal.span_le, Set.insert_subset_iff]
  refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset ⟨⟨h.1.prime, i.2 ⟨h.1.p_mem, h.1.zeta_mem, h.1.zeta'_mem⟩⟩, fun 𝔮 ⟨_, k⟩ le => ?_⟩).trans
    (by exact_mod_cast Finset.card_le_three)
  obtain ⟨_, _, _⟩ := i.1 k
  exact h.2 (by apply h.1.of_le <;> assumption) le

theorem exists_level_dzeta_notMem (hS : S.Full) (h𝔭 : S.IsLink 𝔭) (hψ : ψ ∈ S.homs (ZMod p)) (hσ : ∃ g, F.ε g = 1 ∧ ψ g ≠ 0) :
    HoldsAtLargerLevel S fun T h => ∀ V (hV : T ≤ V), Spares S V 𝔭 → ∀ 𝔮 ≤ 𝔭.comap (down (h.trans hV)), Minimal V.IsLink 𝔮 → V.zetaDifferential ψ ∉ 𝔮 := by
  obtain ⟨g, e, ne⟩ := hσ
  obtain ⟨y, hy⟩ := exists_σ F
  have z : bar F.dε g = 0 := by rw [bar, UnitsAndCharacters.dε_eq_zero.2 e, map_zero]
  refine (exists_level_card_lt_height hS (isSimple_of_isLink h𝔭) (isJet_dir (η := ![F.dε, up ψ]) (Fin.forall_fin_two.2 ⟨dir_dε, dir_up hψ⟩)
    ((Near.linearIndependent_iff_minor _).2 ⟨![y, g], by simpa [Matrix.det_fin_two, hy, z]⟩))).mono Filter.univ_mem fun T le _ k V le' s 𝔮 l m d => ?_
  exact (height_link m).not_gt (k V le' s 𝔮 l m.1.prime m.1.p_mem (Fin.forall_fin_succ.2
    ⟨by rw [Matrix.cons_val_zero, zetaMul_one]; exact m.1.zeta_mem, Fin.forall_fin_two.2 ⟨m.1.zeta'_mem, d⟩⟩))

theorem comap_norm_down (h : S ≤ T) (le : F' ≤ F) :
    (𝔭.comap (down h)).comap (norm T le) = (𝔭.comap (norm S le)).comap (down (S := S.above le) (T := T.above le) h) := by
  rw [Ideal.comap_comap, Ideal.comap_comap, norm_down]

theorem HoldsAtLargerLevel.below (le : F' ≤ F) {P} (h : HoldsAtLargerLevel (S.above le) P) : HoldsAtLargerLevel S fun T _ => ∃ T' l, T' ≤ T.above le ∧ P T' l := fun 𝒬 h𝒬 => by
  obtain ⟨T, l, new, k⟩ := h _ (fresh_prime h𝒬 le)
  refine ⟨⟨_, S.isLevel.union (isPrimeSet_primesOf F.G T.isLevel.finite)⟩, fun _ => .inl, fun w m n => ?_, T, l, fun w m => .inr ⟨w, m, w.mem_prime_self _⟩, k⟩
  obtain ⟨v, hv, g, hg, rfl⟩ := Or.resolve_left m n
  exact new v hv (mt (S.smul_mem_iff hg).2 n) ⟨g, hg, rfl⟩

theorem exists_level_isLink_above (hS : S.Full) (h : F.IsStep F' ψ) (hψ : ψ ∈ S.homs (ZMod p)) (h𝔭 : S.IsZero 𝔭) (ht : S.zetaDifferential ψ ∉ 𝔭) :
    HoldsAtLargerLevel S fun T hT => (T.above h.le).IsLink ((𝔭.comap (down hT)).comap (norm T h.le)) := by
  obtain ⟨η, hη, rfl⟩ := (step_lift hS h hψ).1
  obtain ⟨η', l⟩ := exists_layer_of_step h
  have pl := plain (exists_deep hS) h𝔭
  refine (exists_level_above_L1 S h.le).bind pl.fresh fun T le s L1 => ?_
  have z := isZero_up h𝔭 le s
  have := h𝔭.prime
  obtain ⟨si, -, k⟩ := l.isSimple (S.homs_mono le hη) z (by rwa [zetaMul_mem_down h𝔭 le s (dir_hom hη), ← dzeta_bar_mem h𝔭.p_mem hη])
  replace k := k one_pos F.σ T.σ_mem
  rw [← show F'.σ = F.σ ∘ Fld.res h.le from funext fun g => by rw [σ, h.dε_eq, Function.comp_apply, σ], dzeta_σ_mem si.p_mem] at k
  refine ((exists_level_isLink (full h.f1.2 L1) si k).below h.le).mono (pl.up le).fresh fun V le' s' ⟨U, l1, l2, L⟩ => ?_
  rw [← comap_down_down le le', comap_norm_down, ← comap_down_down l1 l2]
  exact isLink_up L l2 (Spares.up (S := T.above h.le) (fun w (a : w ∈ V.above h.le) b => (collides_norm z.p_mem h.le).not.2 (s' w a b)) l1)

end ArtinAllFields.BaseChange₃
