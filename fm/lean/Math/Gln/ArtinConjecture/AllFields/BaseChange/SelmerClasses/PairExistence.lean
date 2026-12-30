import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {V : F.Lev} {w : Place p} {𝔭 : Ideal S.Λ}
open AuxiliaryPrimeTowers

theorem AuxiliaryPrimeTowers.comm₂_le : comm₂ S ≤ clKer F.G S.set := Subgroup.commutator_le_left _ _
theorem AuxiliaryPrimeTowers.toCl_eq_one {g} : S.toCl g = 1 ↔ g ∈ clKer F.G S.set := QuotientGroup.eq_one_iff _
theorem AuxiliaryPrimeTowers.add_le (le : S ≤ T) (h : w ∈ T) : S.add w ≤ T := fun _ k => Or.elim k (@le _) fun ⟨_, hg, e⟩ => e ▸ (T.smul_mem_iff hg).2 h

theorem exists_pair_near {h g : F.G} (hh : h ∈ comm₂ S) (hg : F.ε g = 1) {X : Set (Place p)} (hX : (Place.char '' X).Finite) {𝒰 𝒰' : Set (𝔾 p)}
    (u : 𝒰 ∈ nhds g.1) (u' : 𝒰' ∈ nhds (g * h).1) : ∃ q q' η, IsPair S h q q' η ∧ (g : 𝔾 p)⁻¹ * q.φ ∈ ramKer F.G S.set ∧
      (∀ a : 𝔾 p, a • q.w ∉ X ∧ a • q'.w ∉ X) ∧ q.φ ∈ 𝒰 ∧ q'.φ ∈ 𝒰' := by
  obtain ⟨q, n, r, m, a⟩ := exists_new S hg u hX
  obtain ⟨q', n', r', m', a'⟩ := exists_new (S.add q.w) (by rw [map_mul, hg, S.has_ε h (comm₂_le hh), one_mul]) u' hX
  have fr : (q.φ * h)⁻¹ * q'.φ ∈ ramKer F.G S.set := by
    convert mul_mem (conj_mem_ramKer h⁻¹.2 (inv_mem r)) (ramKer_mono le_rfl (S.le_add q.w) r') using 1; push_cast; group
  obtain ⟨η, h1, h2, h3, h4⟩ := exists_pair_hom n n' (Subgroup.commutator_mono (K₁ := F.ε.ker) (K₂ := F.ε.ker) S.has_ε S.has_ε hh) fr
  exact ⟨q, q', η, ⟨hh, n, n', fr, h1, h2, h3, h4⟩, r, fun g => ⟨a g, a' g⟩, m, m'⟩

theorem exists_pair {h g : F.G} (hh : h ∈ comm₂ S) (hg : F.ε g = 1) {X : Set (Place p)} (hX : (Place.char '' X).Finite) :
    ∃ q q' η, IsPair S h q q' η ∧ (g : 𝔾 p)⁻¹ * q.φ ∈ ramKer F.G S.set ∧ ∀ a : 𝔾 p, a • q.w ∉ X ∧ a • q'.w ∉ X :=
  let ⟨q, q', η, a, b, c, _⟩ := exists_pair_near hh hg hX Filter.univ_mem Filter.univ_mem
  ⟨q, q', η, a, b, c⟩

theorem exists_fresh_pair {h : F.G} (hh : h ∈ comm₂ S) {𝒬} (h𝒬 : 𝒬 ∈ fresh F) {𝒰 : Set S.LevelClassGroup} (h𝒰 : IsOpen 𝒰)
    (hne : ∃ g, F.ε g = 1 ∧ S.toCl g ∈ 𝒰) :
    ∃ q q' η, IsPair S h q q' η ∧ cl F.G S.set q.φ ∈ 𝒰 ∧ q.w.prime F.G ⊆ 𝒬 ∧ q'.w.prime F.G ⊆ 𝒬 := by
  obtain ⟨A, X, a, b, c, d⟩ := mem_fresh.1 h𝒬
  obtain ⟨g, e, hg⟩ := hne
  have eh : F.ε h = 1 := S.has_ε h (comm₂_le hh)
  have o : IsOpen (Subtype.val '' (S.toCl ⁻¹' 𝒰)) := F.K.isOpen.isOpenMap_subtype_val _ (h𝒰.preimage S.toCl.continuous)
  obtain ⟨_, ⟨y, hy, rfl⟩, h2⟩ := mem_closure_iff.1 (b ⟨g.2, e⟩) _ o ⟨g, hg, rfl⟩
  obtain ⟨_, ⟨_, ⟨⟨z, hz, rfl⟩, h3⟩, rfl⟩, h4⟩ := mem_closure_iff.1 (b ⟨(y * h).2, (epsKer p).mul_mem h2.2 eh⟩) _
    (isOpenMap_mul_right h.1 _ (o.inter a)) ⟨y, ⟨⟨y, hy, rfl⟩, h2.1⟩, rfl⟩
  obtain ⟨q, q', η, P, -, k, ⟨⟨φ, hφ, eφ⟩, m⟩, m'⟩ := exists_pair_near (g := z) hh (((epsKer p).mul_mem_cancel_right eh).1 h4.2) c
    ((o.inter a).mem_nhds ⟨⟨z, hz, rfl⟩, h3⟩) (a.mem_nhds h4.1)
  exact ⟨q, q', η, P, by rwa [← eφ, cl_coe], fun _ ⟨z, hz, e⟩ => e ▸ d _ P.fst.deep.deep P.fst.one _ m P.fst.deep.isFrob z hz (k z).1,
    fun _ ⟨z, hz, e⟩ => e ▸ d _ P.snd.deep.deep P.snd.one _ m' P.snd.deep.isFrob z hz (k z).2⟩

variable (S T) in
def PairIn (h : F.G) (η : F.G → ℤ_[p]) : Prop := ∃ q q', IsPair S h q q' η ∧ q.w ∈ T ∧ q'.w ∈ T
theorem PairIn.mono {h η} (k : PairIn S T h η) (le : T ≤ V) : PairIn S V h η := let ⟨q, q', a, b, c⟩ := k; ⟨q, q', a, le b, le c⟩
theorem PairIn.hom {h η} (k : PairIn S T h η) (le : S ≤ T) : η ∈ T.homs ℤ_[p] :=
  let ⟨_, _, a, b, c⟩ := k; Lev.homs_mono _ (AuxiliaryPrimeTowers.add_le (AuxiliaryPrimeTowers.add_le le b) c) a.hom

theorem exists_level_pairIn {ι : Type} [Finite ι] {h : ι → F.G} (hh : ∀ i, h i ∈ comm₂ S) : HoldsAtLargerLevel S fun T _ => ∃ η : ι → _, ∀ i, PairIn S T (h i) (η i) := by
  intro 𝒬 h𝒬
  choose q q' η P _ a b using fun i => exists_fresh_pair (hh i) h𝒬 isOpen_univ ⟨1, map_one _, trivial⟩
  obtain ⟨T, le, c, d⟩ := exists_addAll S (Sum.elim (fun i => (q i).w) fun i => (q' i).w)
  refine ⟨T, le, fun w x y => ?_, η, fun i => ⟨_, _, P i, c (.inl i), c (.inr i)⟩⟩
  obtain ⟨i | i, k⟩ := d w x y
  exacts [a i k, b i k]

theorem AuxiliaryPrimeTowers.plain (d : ∃ w ∈ S, w.IsDeep F.G) (h : S.IsZero 𝔭) : IsPlain S 𝔭 :=
  let ⟨w, a, b⟩ := d
  ⟨h.prime, h.p_mem, by_contra fun k => h.free w a fun g hg => not_not.1 fun n => k ⟨g, b.2 ⟨hg, g.2⟩, n⟩⟩

end ArtinAllFields.BaseChange₃
