import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic

open Filter Topology Function NumberField IsDedekindDomain Matrix
open GaussianFoundations.Ideles (Class Place primeClass pnorm)
open GaussianFoundations LanglandsGroupTheory
open Subgroup (normalizer zpowers)
open GaussianFoundations.Motives (GalQ Qbar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.Free
open FeedP IsArtinParameterOf

section
variable {E : Type} [Field E] [NumberField E]

theorem left {M : Model} (Λ : Labels M.N E) (η) : ∃ χ, R Λ χ η := by
  obtain ⟨α, r, a⟩ := FormsAsCovers.Close.exists_represents Λ (ModelCorollaries.Statement.isChar_mat (rep η))
  have one : ∀ᶠ v in cofinite, (α v).card = 1 := (Λ.eventually_exists.and a).mono fun v ⟨⟨u, hu⟩, a⟩ => by
    have := a u hu 0
    simpa [Forms.powerSum] using this.symm
  obtain ⟨f, hf⟩ := GoodFieldModel.Hecke.form GoodFieldModel.s_member ((GoodFieldModel.s_hecke GoodFieldModel.s_member M.L M.Θ M.equipped E α one).1 r) one
  obtain ⟨χ, hχ⟩ := GoodFieldModel.Hecke.central f
  refine ⟨χ, ?_⟩
  filter_upwards [a, one, hf, LanglandsGroupTheory.eventually_charAt χ] with w a o s b u m
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 o
  have := a u m 1
  refine Subtype.ext (Eq.trans ?_ ((hχ w _ s).symm.trans b))
  simpa [Forms.powerSum, hz, rep_apply] using this

theorem art' {M : Model} (Λ : Labels M.N E) : ∃ art : HCh E ≃* (Λ.group →ₜ* Circle), ∀ χ η, art χ = η ↔ ∀ᶠ w in cofinite, ∀ u, Λ.IsFrob w u → η u = χ (primeClass w) := by
  choose f hf using exists_right Λ
  choose g hg using left Λ
  exact ⟨⟨⟨f, g, fun χ => (hg _).left (hf χ), fun η => (hf _).right (hg η)⟩, fun χ ψ => (hf _).right ((hf χ).mul (hf ψ))⟩,
    fun χ η => ⟨fun e => e ▸ hf χ, (hf χ).right⟩⟩

theorem dict_of_relIndex_eq_card_gal (M : Model) (Λ : Labels M.N E)
    (i : Λ.group.relIndex (normalizer (Λ.group : Set M.Z)) = Nat.card Gal(E/ℚ)) : CharactersAreHeckeCharacters Λ.group E := by
  obtain ⟨art, a⟩ := art' Λ
  obtain ⟨d, s, h⟩ := t_moves M E Λ _ mem_nrm i
  refine ⟨d, art, s, fun g => ⟨(h g).1, fun χ => (a _ _).2 ?_, fun χ k => ?_⟩⟩
  · filter_upwards [(h g).2, mv_prime (d g) χ, (MovesP.tendsto_back (d g)).eventually ((a χ _).1 rfl)] with w p q r u f
    rw [q]; exact r _ ((p u f).1 _ rfl)
  · filter_upwards [(h g).2, (a χ _).1 rfl, Λ.eventually_exists] with w p r ⟨u, f⟩ e
    rw [← r u f]
    have : Subgroup.closure (Set.range fun v : Λ.group => (g.1 * v) ^ orderOf (d g)) ≤ (componentMapKernel (art χ)).map Λ.group.subtype := by
      rw [Subgroup.closure_le]
      rintro _ ⟨v, rfl⟩
      let v' : normalizer (Λ.group : Set M.Z) := ⟨v, Subgroup.le_normalizer v.2⟩
      have : ((g * v') ^ orderOf (d g)).1 ∈ Λ.group := (h _).1.1 (by rw [map_pow, map_mul, (h v').1.2 v.2, mul_one, pow_orderOf_eq_one])
      exact ⟨⟨_, this⟩, k v _ rfl, rfl⟩
    obtain ⟨x, m, e⟩ := this ((p u f).2 e)
    exact Subtype.ext e ▸ m

end

theorem stage' (M : Model) :
    ∃ I : Subgroup M.Z, IsOpen (I : Set M.Z) ∧ ∀ H : Subgroup M.Z, IsOpen (H : Set M.Z) → ∃ (E : Type) (_ : Field E) (_ : NumberField E),
      CharactersAreHeckeCharacters H E ∧ (H.Normal → IsGalois ℚ E) ∧ (H ≤ I → IsTotallyComplex E) := by
  obtain ⟨L, _, _, _, S, q, -, named⟩ := FiniteCoverTheory.Join.exists_stage M.equipped M.absolute
  have := S.ground.large
  let M' : Model := ⟨L, S.Θ, M.Z, S.E.toCover, q, S.absolute⟩
  let γ : M.Z →ₜ* GalQ := S.T.galois
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos
  refine ⟨pre γ (MulAction.stabilizer _ i), (stabilizer_isOpen_of_isIntegral i).preimage γ.continuous, fun H o => ?_⟩
  have o' : IsOpen (H.map γ.toMonoidHom : Set GalQ) := γ.1.isOpenMap_of_sigmaCompact S.T.surjective γ.continuous _ o
  let k := IntermediateField.fixedField (H.map γ.toMonoidHom)
  have e : k.fixingSubgroup = H.map γ.toMonoidHom := InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ o'⟩
  have fd : FiniteDimensional ℚ k := (InfiniteGalois.isOpen_iff_finite k).1 (by rw [e]; exact o')
  have : NumberField k := {}
  obtain ⟨Λ, n⟩ := named k k (.refl _)
  have e' : H = pre γ k.fixingSubgroup := by
    rw [e]; exact (Subgroup.comap_map_eq_self fun z m => FiniteCoverTheory.FiniteCovers.out S ⟨H, o⟩ z m).symm
  have eq : Λ.group = H := by rw [e']; exact Subgroup.ext n.mem_iff
  refine ⟨k, _, this, (congrArg (CharactersAreHeckeCharacters · k) eq).mp (dict_of_relIndex_eq_card_gal M' Λ ?_), fun N => (InfiniteGalois.normal_iff_isGalois k).1 (e ▸ N.map _ S.T.surjective),
    fun l => complex (x := ⟨i, (IntermediateField.mem_fixedField_iff _ _).2 ?_⟩) (Subtype.ext hi)⟩
  · show Λ.group.relIndex (normalizer (Λ.group : Set M.Z)) = _
    refine Eq.trans ?_ (count k)
    rw [eq]
    generalize k.fixingSubgroup = F at e'
    rw [e', ← Subgroup.comap_normalizer_eq_of_surjective F S.T.surjective, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective S.T.surjective]
  · rintro _ ⟨z, m, rfl⟩; exact l m

theorem feed (M : Model) : Types { G := M.Z.ker } ∧ Hilbert { G := M.Z.ker } := by
  obtain ⟨I, o, h⟩ := stage' M
  refine ⟨types t_weil (I := I.subgroupOf M.Z.ker) (o.preimage continuous_subtype_val) fun V ⟨n, v⟩ l => ?_, hilbert heckeCharacterHilbertNinety_holds fun V v => ?_⟩
  all_goals obtain ⟨E, _, _, a, b, c⟩ := h (pre (snd M.Z) V) (v.preimage (snd M.Z).continuous)
  · refine ⟨E, _, _, b (n.comap _), c fun z m => ?_, dic v a⟩
    have : M.Z.phase z ∈ I := l m
    rwa [M.Z.phase_apply, I.mul_mem_cancel_left (UniquenessHypothesesOverField.real_mem o _)] at this
  · exact ⟨E, _, _, dic v a⟩

section
variable {G G' Γ : Cpt} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {S : G → G' → Prop}

theorem eq_pre (h : Over γ) {V : Subgroup G} (o : IsOpen (V : Set G)) : ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ V = pre γ U :=
  ⟨V.map γ.toMonoidHom, γ.1.isOpenMap_of_sigmaCompact h.1 γ.continuous _ o, (Subgroup.comap_map_eq_self
    (h.2.isPreconnected.subset_isClopen ⟨V.isClosed_of_isOpen o, o⟩ ⟨1, one_mem _, one_mem _⟩)).symm⟩

theorem tw (h : OneSidedClosedCorrespondence γ γ' S) (one : S 1 1) {U : Subgroup Γ} (o : IsOpen (U : Set Γ)) (η : pre γ U →ₜ* Circle) :
    ∃ η' : pre γ' U →ₜ* Circle, ∀ (g : pre γ U) (g' : pre γ' U), S g g' → η g = η' g' := by
  obtain ⟨f, c, e⟩ := h.twin U o (fun g => if m : g ∈ pre γ U then η ⟨g, m⟩ else 0) ⟨1, rep η, funext fun g => by simp [tr, rep_apply]⟩
  obtain ⟨ρ, k⟩ := IsUnitaryRepCharacter.rep (d := 1) c ((e 1 1 one (by simp)).symm.trans (by
    rw [dite_eq_left (one_mem _), show η ⟨1, one_mem _⟩ = 1 from map_one η]; simp))
  refine ⟨detCharacter₃ ρ, fun g g' r => Subtype.ext ?_⟩
  have := (e g g' r g.2).trans (congrFun k g').symm
  rw [dite_eq_left g.2, tr, trace_fin_one] at this
  exact this.trans (det_fin_one _).symm

theorem one_one (h : OneSidedClosedCorrespondence γ γ' S) : S 1 1 := by
  obtain ⟨g, r⟩ := h.total 1
  simpa using h.pow _ _ 0 r

theorem total (h : OneSidedClosedCorrespondence γ γ' S) {U : Subgroup Γ} (v : pre γ U) : ∃ v' : pre γ' U, S v v' :=
  let ⟨g, r⟩ := h.total v; ⟨⟨g, show γ' g ∈ U from h.same _ _ r ▸ v.2⟩, r⟩

theorem hilbert' (h : Strong γ γ' S) (H : Hilbert G) : Hilbert G' := by
  obtain ⟨a, a', h, h'⟩ := h
  intro V g' p η' o n nm pr b k
  obtain ⟨U, u, rfl⟩ := eq_pre a' o
  obtain ⟨g, e⟩ := a.1 (γ' g')
  obtain ⟨η, t⟩ := tw h' (one_one h') u η'
  have n₀ : Normalises g (pre γ U) := fun x => by
    obtain ⟨x', c⟩ := a'.1 (γ x)
    have := n x'
    simp only [mem_pre, map_mul, map_inv] at this ⊢
    rwa [e, ← c]
  obtain ⟨ψ, f⟩ := H (pre γ U) g p η (u.preimage γ.continuous) n₀ (by rwa [mem_pre, e]) pr (by rwa [mem_pre, map_pow, e, ← map_pow]) fun v x c => by
    obtain ⟨y, r⟩ := h.total (g * v)
    have r' := h.pow _ _ p r
    rw [← c] at r'
    have m : γ' (g'⁻¹ * y) ∈ U := by rw [map_mul, ← h.same _ _ r, map_inv, ← e, map_mul, inv_mul_cancel_left]; exact v.2
    exact (t ⟨_, show γ' _ ∈ U from h.same _ _ r' ▸ x.2⟩ x r').symm.trans (k ⟨_, m⟩ _ (by simp))
  obtain ⟨ψ', t'⟩ := tw h (one_one h) u ψ
  refine ⟨ψ', fun v' x' c => ?_⟩
  obtain ⟨v, r⟩ := total h' v'
  have r' := h.conj _ _ g⁻¹ g'⁻¹ r (by rw [map_inv, map_inv, e])
  rw [inv_inv, inv_inv, ← c] at r'
  rw [t v' v r, f v ⟨_, (MovesP.mem n₀ _).2 v.2⟩ rfl, t' v v' r, t' _ x' r']

theorem types' (h : Strong γ γ' S) (H : Types G) : Types G' := by
  obtain ⟨a, a', h, h'⟩ := h
  intro X o
  obtain ⟨U₀, u₀, rfl⟩ := eq_pre a' o
  obtain ⟨V, N, c, m, le, o, c2, add, root, η, cη, e1, e0⟩ := H (pre γ U₀) (u₀.preimage γ.continuous)
  obtain ⟨U, u, rfl⟩ := eq_pre a o
  have NU : U.Normal := by have := N.map γ.toMonoidHom a.1; rwa [Subgroup.map_comap_eq_self_of_surjective a.1] at this
  obtain ⟨c', ec⟩ := a'.1 (γ c)
  choose T t using tw h' (one_one h') u
  have un (χ' : pre γ' U →ₜ* Circle) (χ : CircleCharacters (pre γ U)) (k : ∀ (g : pre γ U) (g' : pre γ' U), S g g' → χ g = χ' g') : (T χ').1 = χ := MonoidHom.ext fun g => by
    obtain ⟨g', r⟩ := total h g
    exact (t χ' g' g r).symm.trans (k g g' r).symm
  let m' (χ : CircleCharacters (pre γ' U)) : ℤ := if k : Continuous χ then m (T ⟨χ, k⟩).1 else 0
  have v (χ : pre γ' U →ₜ* Circle) : m' χ.1 = m (T χ).1 := dite_eq_left χ.2
  have w (g g') (e : γ' g' = γ g) (χ : pre γ' U →ₜ* Circle) : m' (act g' χ.1) = m (act g (T χ).1) := by
    have : Continuous (act g' χ.1) := χ.2.comp (Continuous.subtype_mk (show Continuous fun x : pre γ' U => g'⁻¹ * x.1 * g'⁻¹⁻¹ by fun_prop) _)
    refine (v ⟨_, this⟩).trans (congrArg m (un _ _ fun x x' r => ?_))
    exact (t χ (MulAut.conjNormal g'⁻¹ x') (MulAut.conjNormal g⁻¹ x) (h.conj _ _ g⁻¹ g'⁻¹ r (by rw [map_inv, map_inv, e]))).symm
  obtain ⟨η', tη⟩ := tw h (one_one h) u ⟨η, cη⟩
  refine ⟨pre γ' U, inferInstance, c', m', Subgroup.comap_mono ((Subgroup.comap_le_comap_of_surjective a.1).1 le), u.preimage γ'.continuous,
    by rwa [mem_pre, map_pow, ec, ← map_pow], fun χ ψ k l => ⟨?_, ?_⟩, fun χ n k p z => ?_, η'.1, η'.2, by rw [v, un _ η tη, e1], fun g' n => ?_⟩
  · refine (v (⟨χ, k⟩ * ⟨ψ, l⟩)).trans ?_
    rw [un _ ((T ⟨χ, k⟩).1 * (T ⟨ψ, l⟩).1) fun g g' r => congrArg₂ (· * ·) (t _ g' g r).symm (t _ g' g r).symm, (add _ _ (T _).2 (T _).2).1, ← v, ← v]
  · exact (w c c' ec ⟨χ, k⟩).trans (by rw [(add _ _ (T _).2 cη).2, ← v])
  · obtain ⟨ψ, cψ, f⟩ := root (T ⟨χ, k⟩).1 n (T _).2 p fun g => by
      obtain ⟨g', e⟩ := a'.1 (γ g)
      exact (w g g' e ⟨χ, k⟩).symm.trans (z g')
    obtain ⟨ψ', tψ⟩ := tw h (one_one h) u ⟨ψ, cψ⟩
    obtain ⟨j, j0, f⟩ := isOfFinOrder_iff_pow_eq_one.1 f
    refine ⟨ψ'.1, ψ'.2, isOfFinOrder_iff_pow_eq_one.2 ⟨j, j0, MonoidHom.ext fun g' => ?_⟩⟩
    obtain ⟨g, r⟩ := total h' g'
    have f : (ψ g ^ n / T ⟨χ, k⟩ g) ^ j = 1 := DFunLike.congr_fun f g
    rw [← t _ g' g r, show ψ g = ψ' g' from tψ g g' r] at f
    exact f
  · obtain ⟨g, e⟩ := a.1 (γ' g')
    rw [w g g' e.symm, un _ η tη]
    refine e0 g fun i => n ?_
    obtain ⟨_, ⟨j, rfl⟩, y, i', rfl⟩ := Subgroup.mem_sup_of_normal_right.1 i
    have : (c' ^ j)⁻¹ * g' ∈ pre γ' U := by
      rw [mem_pre, map_mul, ← e, map_inv, map_zpow, ec, map_mul, map_zpow, inv_mul_cancel_left]; exact i'
    simpa using Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers c' j) this
end

end GeneralLinearForms.Unique.Free
