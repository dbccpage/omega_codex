import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.OpenSubgroups

open Filter Topology Function NumberField IsDedekindDomain
open GaussianFoundations.Ideles (Class Place primeClass pnorm)
open SteinbergRankThree (classNorm primeUnder)
open GaussianFoundations LanglandsGroupTheory
open Maass.Legs (primesAbove mem_primesAbove eventually_primesAbove)
open scoped Classical

noncomputable section
open Subgroup (normalizer zpowers)
namespace GeneralLinearForms.Unique.FeedP
open UniquenessHypothesesOverField

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (V : Subgroup G) (E : Type) [Field E] [NumberField E]
def HeckeCharactersUpToLine : Prop := ∃ (d : normalizer (V : Set G) →* Gal(E/ℚ)) (T : (V →ₜ* Circle) →* HCh E) (R : HCh E →* (V →ₜ* Circle)), Surjective d ∧
  (∀ η, R (T η) = η) ∧ (∀ χ (n : ℕ), 0 < n → ∃ l, T (R χ) = χ * l ^ n) ∧ ∀ g, (d g = 1 ↔ g.1 ∈ V) ∧
  (∀ χ, R (mv (d g) χ) = (R χ).comp (cj g)) ∧ (∀ η, mv (d g) (T η) = T (η.comp (cj g))) ∧
  ∀ η : V →ₜ* Circle, (∀ v x : V, x.1 = (g * v) ^ orderOf (d g) → η x = 1) → ∀ᶠ w in cofinite, back (d g) w = w → T η (primeClass w) = 1
end

def pull {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] (f : A →ₜ* B) : (B →ₜ* Circle) →* (A →ₜ* Circle) :=
  .mk' (·.comp f) fun _ _ => rfl

def snd (Z : Flow) : Z →ₜ* Z.ker := ⟨Z.phase.codRestrict _ Z.pos_phase, Z.continuous_phase.subtype_mk _⟩
theorem snd_val {Z : Flow} (g : Z.ker) : snd Z g = g := Subtype.ext (phase_ker g.2)

variable {E : Type} [Field E] [NumberField E]

theorem dic {Z : Flow} {V : Subgroup Z.ker} (o : IsOpen (V : Set Z.ker)) (h : CharactersAreHeckeCharacters (pre (snd Z) V) E) : HeckeCharactersUpToLine V E := by
  obtain ⟨d, art, s, h⟩ := h
  have o' : IsOpen (pre (snd Z) V : Set Z) := o.preimage (snd Z).continuous
  have m (g : Z.ker) : g.1 ∈ pre (snd Z) V ↔ g ∈ V := by show snd Z g ∈ V ↔ _; rw [snd_val]
  have n (z : Z) : z ∈ normalizer (pre (snd Z) V : Set Z) ↔ snd Z z ∈ normalizer (V : Set Z.ker) := by
    rw [← Subgroup.comap_normalizer_eq_of_surjective V fun g => ⟨g.1, snd_val g⟩]; rfl
  let j : normalizer (V : Set Z.ker) →* normalizer (pre (snd Z) V : Set Z) := .mk' (fun g => ⟨g.1, (n _).2 (by rw [snd_val]; exact g.2)⟩) fun _ _ => rfl
  let π : pre (snd Z) V →ₜ* V := ⟨.mk' (fun z => ⟨snd Z z, z.2⟩) fun _ _ => Subtype.ext (map_mul (snd Z) _ _), Continuous.subtype_mk (by fun_prop) _⟩
  let ι : V →ₜ* pre (snd Z) V := ⟨.mk' (fun v => ⟨v.1, (m _).2 v.2⟩) fun _ _ => rfl, Continuous.subtype_mk (by fun_prop) _⟩
  refine ⟨d.comp j, art.symm.toMonoidHom.comp (pull π), (pull ι).comp art.toMonoidHom, fun δ => ?_, fun η => ?_, fun χ k p => ?_,
    fun g => ⟨(h (j g)).1.trans (m _), fun χ => congrArg (pull ι) ((h (j g)).2.1 χ), fun η => art.injective ?_, fun η k => (h (j g)).2.2 _ fun v x e => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := s δ
    refine ⟨⟨_, (n _).1 z.2⟩, ?_⟩
    have : j ⟨_, (n _).1 z.2⟩ = ⟨_, Subgroup.le_normalizer (real_mem o' (-Z.pos z))⟩ * z := Subtype.ext (Z.phase_apply _)
    rw [MonoidHom.comp_apply, this, map_mul, (h _).1.2 (real_mem o' _), one_mul]
  · show pull ι (art (art.symm _)) = _
    rw [art.apply_symm_apply]
    exact ContinuousMonoidHom.ext fun v => congrArg η (Subtype.ext (snd_val _))
  · let l : pre (snd Z) V →ₜ* pre (snd Z) V := ⟨.mk' (fun z => ⟨_, real_mem o' (-Z.pos z / k)⟩) fun _ _ => Subtype.ext (by
      simp only [Subgroup.coe_mul, Z.pos_mul, ← Z.real_add]; congr 1; ring),
      Continuous.subtype_mk (Z.continuous_real.comp ((Z.continuous_pos.comp continuous_subtype_val).neg.div_const _)) _⟩
    refine ⟨art.symm ((art χ).comp l), art.injective ?_⟩
    rw [map_mul, map_pow, art.apply_symm_apply]
    refine (art.apply_symm_apply _).trans (ContinuousMonoidHom.ext fun z => ?_)
    rw [mul_comm, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply]
    show art χ _ = art χ _ ^ k * _
    rw [← map_pow, ← map_mul]
    refine congrArg (art χ) (Subtype.ext ?_)
    show Z.phase z = Z.real (-Z.pos z / k) ^ k * z
    rw [← Z.real_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 p.ne'), Z.phase_apply]
  · refine ((h (j g)).2.1 _).trans ?_
    show (art (art.symm _)).comp _ = art (art.symm _)
    rw [art.apply_symm_apply, art.apply_symm_apply]
    refine ContinuousMonoidHom.ext fun z => congrArg η (Subtype.ext ?_)
    show snd Z (g.1.1⁻¹ * z * g.1.1) = g.1⁻¹ * snd Z z * g.1
    rw [map_mul, map_mul, map_inv, snd_val]
  · show art (art.symm _) x = 1
    rw [art.apply_symm_apply]
    refine k (π v) (π x) ?_
    show snd Z x = _
    rw [e, map_pow, map_mul]
    exact congrArg (fun y => (y * snd Z v) ^ _) (snd_val g.1)

theorem hilbert (h67 : HeckeCharacterHilbertNinety) {G : Cpt} (h : ∀ V : Subgroup G, IsOpen (V : Set G) → ∃ (E : Type) (_ : Field E) (_ : NumberField E), HeckeCharactersUpToLine V E) : Hilbert G := by
  intro V g₀ p η o n a pr b k
  obtain ⟨E, _, _, d, T, R, -, RT, -, h⟩ := h V o
  let g : normalizer (V : Set G) := ⟨g₀, (mem_nrm _).2 n⟩
  have := Fact.mk pr
  obtain rfl : orderOf (d g) = p := orderOf_eq_prime (by rw [← map_pow]; exact (h _).1.2 b) fun e => a ((h g).1.1 e)
  obtain ⟨ψ, e⟩ := h67 E (d g) (T η) pr (by
    simp only [← map_pow, fun g => (h g).2.2.1 η, ← map_prod]
    refine (congrArg T (ContinuousMonoidHom.ext fun v => ?_)).trans T.map_one
    have (n : ℕ) : ∃ x : V, x.1 = (g₀ ^ n)⁻¹ * (g₀ * v) ^ n ∧ (∏ i ∈ Finset.range n, η.comp (cj (g ^ i))) v = η x := by
      induction n with
      | zero => exact ⟨1, by simp, by rw [map_one]; rfl⟩
      | succ n ih =>
        obtain ⟨x, a, b⟩ := ih
        refine ⟨cj (g ^ n) v * x, ?_, by rw [Finset.prod_range_succ, ContinuousMonoidHom.mul_apply, b, map_mul, mul_comm]; rfl⟩
        show (g₀ ^ n)⁻¹ * v * g₀ ^ n * x = _
        rw [a]; simp [pow_succ', mul_assoc]
    obtain ⟨x, c, e⟩ := this (orderOf (d g))
    have := k v (⟨_, b⟩ * x) (by simp [c])
    rw [map_mul, k 1 ⟨_, b⟩ (by simp), one_mul] at this
    exact e.trans this) ((h g).2.2.2 η k)
  refine ⟨R ψ, fun v x c => ?_⟩
  have := congrArg R (eq_div_iff_mul_eq'.1 e)
  rw [map_mul, RT, (h g).2.1] at this
  obtain rfl : x = cj g v := Subtype.ext c
  exact eq_div_iff_mul_eq'.2 (DFunLike.congr_fun this v)

theorem zero {A : Type} [CommGroup A] {m : A → ℤ} (h : ∀ a b, m (a * b) = m a + m b) {a b : A} (k : ∀ n : ℕ, 0 < n → ∃ l, a = b * l ^ n) : m a = m b := by
  let f : A →* Multiplicative ℤ := .mk' (fun a => .ofAdd (m a)) h
  obtain ⟨l, e⟩ := k _ (m a - m b).natAbs.succ_pos
  have : m (l ^ (m a - m b).natAbs.succ) = (m a - m b).natAbs.succ • m l := f.map_pow l _
  refine sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (m a - m b).natAbs.succ) ⟨m l, ?_⟩ (Nat.lt_succ_self _))
  rw [← nsmul_eq_mul, ← this, sub_eq_iff_eq_add', ← h, ← e]

theorem types (h66 : St_weil) {G : Cpt} {I : Subgroup G} (i : IsOpen (I : Set G)) (h : ∀ V : Subgroup G, IsOpenNormal V → V ≤ I →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (_ : IsTotallyComplex E), HeckeCharactersUpToLine V E) : Types G := by
  intro H o
  have o1 : IsOpen ((H ⊓ I : Subgroup G) : Set G) := o.inter i
  have := (H ⊓ I).quotient_finite_of_isOpen o1
  have := Subgroup.finiteIndex_of_finite_quotient (H := H ⊓ I)
  have o2 : IsOpen ((H ⊓ I).normalCore : Set G) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ o1))
  have le := (H ⊓ I).normalCore_le
  have N := (H ⊓ I).normalCore_normal
  generalize (H ⊓ I).normalCore = V at o2 le N
  obtain ⟨E, _, _, _, _, d, T, R, s, RT, TR, h⟩ := h V ⟨N, o2⟩ (le.trans inf_le_right)
  obtain ⟨c, m, c2, a, r, η, e1, e0⟩ := h66 E
  obtain ⟨c, rfl⟩ := s c
  let m' (χ : CircleCharacters V) : ℤ := if k : Continuous χ then m (T ⟨χ, k⟩) else 0
  have v (χ : V →ₜ* Circle) : m' χ.1 = m (T χ) := dif_pos χ.2
  have w (g : normalizer (V : Set G)) (χ : V →ₜ* Circle) : m' (act g.1 χ.1) = m (mv (d g) (T χ)) := by
    rw [(h g).2.2.1, ← v]
    exact congrArg m' (MonoidHom.ext fun x => congrArg χ (Subtype.ext (by simp [normalizerConj_val])))
  refine ⟨V, N, c, m', le.trans inf_le_left, o2, (h (c ^ 2)).1.1 (by rw [map_pow, c2]), fun χ ψ k l => ⟨?_, ?_⟩, fun χ n k p z => ?_, (R η).1, (R η).2, ?_, fun g q => ?_⟩
  · exact (v (⟨χ, k⟩ * ⟨ψ, l⟩)).trans (by rw [map_mul, (a _ _).1, ← v, ← v])
  · exact (w c ⟨χ, k⟩).trans (by rw [(a _ 1).2, ← v])
  · obtain ⟨ψ, f⟩ := r (T ⟨χ, k⟩) n p (s.forall.2 fun g => (w g ⟨χ, k⟩).symm.trans (z g))
    let t : (V →ₜ* Circle) →* CircleCharacters V := .mk' (·.1) fun _ _ => rfl
    have := t.isOfFinOrder (R.isOfFinOrder f)
    rw [map_div, RT, map_div, map_pow, map_pow] at this
    exact ⟨_, (R ψ).2, this⟩
  · rw [v, zero (fun x y => (a x y).1) (TR η), e1]
  · let g' : normalizer (V : Set G) := ⟨g, by rw [Subgroup.normalizer_eq_top]; trivial⟩
    refine (w g' _).trans ((zero (m := fun χ => m (mv (d g') χ)) (fun x y => (a (mv _ x) (mv _ y)).1) (TR η)).trans (e0 _ fun ⟨k, e⟩ => q ?_))
    have := (h ((c ^ k)⁻¹ * g')).1.1 (by rw [map_mul, map_inv, map_zpow, ← e, inv_mul_cancel])
    simpa [g'] using Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers c.1 k) this

end GeneralLinearForms.Unique.FeedP

open GeneralLinearForms.Unique FeedP in
theorem GeneralLinearForms.Unique.s_feed (h66 : St_weil) (h67 : HeckeCharacterHilbertNinety) (h68 : HeckeCharacterArtinEquiv) (h69 : St_moves) : St_feed := by
  intro c M
  obtain ⟨I, o, h⟩ := stage h68 h69 c M
  refine ⟨types h66 (I := I.subgroupOf M.Z.ker) (o.preimage continuous_subtype_val) fun V ⟨n, v⟩ l => ?_, hilbert h67 fun V v => ?_⟩
  all_goals obtain ⟨E, _, _, a, b, c⟩ := h (pre (snd M.Z) V) (v.preimage (snd M.Z).continuous)
  · refine ⟨E, _, _, b (n.comap _), c fun z m => ?_, dic v a⟩
    have : M.Z.phase z ∈ I := l m
    rwa [M.Z.phase_apply, I.mul_mem_cancel_left (UniquenessHypothesesOverField.real_mem o _)] at this
  · exact ⟨E, _, _, dic v a⟩
