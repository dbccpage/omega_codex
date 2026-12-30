import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {𝔭 : Ideal S.Λ} {w : Place p} {𝒬 : Set (Place p)}

namespace AuxiliaryPrimeTowers
variable {R : Type} [CommRing R]

def chi (x : S.Λ →+* R) : F.G →* R := x.toMonoidHom.comp ((of ℤ_[p]).comp S.toCl.toMonoidHom)
theorem chi_apply (x : S.Λ →+* R) (g) : chi x g = x (of _ (S.toCl g)) := rfl
theorem sub_mem_ker {x : S.Λ →+* R} {g} : of ℤ_[p] (S.toCl g) - 1 ∈ RingHom.ker x ↔ chi x g = 1 := by simp [chi_apply, sub_eq_zero]
theorem collides_ker {x : S.Λ →+* R} : S.Collides (RingHom.ker x) w ↔ ∀ g : F.G, ↑g ∈ w.D → chi x g = 1 := by simp only [Lev.Collides, sub_mem_ker]

theorem exists_point (𝔭 : Ideal R) (h : 𝔭.IsPrime) (hp : (p : R) ∈ 𝔭) : ∃ (Ω : Type) (_ : Field Ω) (_ : CharP Ω p) (x : R →+* Ω), RingHom.ker x = 𝔭 :=
  ⟨𝔭.ResidueField, inferInstance, (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (algebraMap R _)]; exact Ideal.algebraMap_residueField_eq_zero.2 hp), _, 𝔭.ker_algebraMap_residueField⟩

theorem chi_eq_one_of_pow [IsDomain R] [CharP R p] {x : S.Λ →+* R} {g} {m : ℕ} (hm : m ≠ 0) (h : chi x g ^ m = 1) : chi x g = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨e, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  rw [ExpChar.pow_prime_pow_mul_eq_one_iff, ← sub_eq_zero, ← geom_sum_mul] at h
  have : IsUnit (∑ i ∈ .range n, of ℤ_[p] (S.toCl g) ^ i) := by
    rw [isUnit_iff]; simpa [PadicInt.isUnit_iff] using hp.coprime_iff_not_dvd.2 hn
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by simpa [chi_apply] using (this.map x).ne_zero))

theorem exists_coset {g : 𝔾 p} {𝒰 : Set (𝔾 p)} (h : 𝒰 ∈ nhds g) : ∃ U : LimitField p, ∀ u ∈ U, g * u ∈ 𝒰 := by
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset ((continuous_const_mul g).tendsto' 1 g (mul_one g) h)
  exact ⟨_, hM⟩

theorem finite_sat {X : Set (Place p)} (h : (Place.char '' X).Finite) : (Place.char '' {w : Place p | w.char ∈ Place.char '' X}).Finite :=
  h.subset (Set.image_preimage_subset _ _)
end AuxiliaryPrimeTowers
open AuxiliaryPrimeTowers

theorem mem_fresh : 𝒬 ∈ fresh F ↔ IsFresh F 𝒬 := by
  refine ⟨fun h => ?_, fun h => Filter.mem_generate_of_mem h⟩
  induction h with
  | basic h => exact h
  | univ => exact ⟨_, ∅, isOpen_univ, fun g h => subset_closure ⟨trivial, h.2⟩, by simp, by simp⟩
  | superset _ le ih =>
    obtain ⟨A, X, a, b, c, d⟩ := ih
    exact ⟨A, X, a, b, c, fun w h1 h2 φ h3 h4 g h5 h6 => le (d w h1 h2 φ h3 h4 g h5 h6)⟩
  | inter _ _ ih ih' =>
    obtain ⟨A, X, a, b, c, d⟩ := ih
    obtain ⟨A', X', a', b', c', d'⟩ := ih'
    refine ⟨_, X ∪ X', a.inter a', fun g hg => mem_closure_iff.2 fun U o hU => ?_, by rw [Set.image_union]; exact c.union c',
      fun w h1 h2 φ h3 h4 g h5 h6 => ⟨d w h1 h2 φ h3.1 h4 g h5 (h6 ∘ .inl), d' w h1 h2 φ h3.2 h4 g h5 (h6 ∘ .inr)⟩⟩
    obtain ⟨y, h1, h2⟩ := mem_closure_iff.1 (b hg) _ (o.inter F.K.isOpen) ⟨hU, hg.1⟩
    obtain ⟨z, h3, h4⟩ := mem_closure_iff.1 (b' ⟨h1.2, h2.2⟩) _ (o.inter a) ⟨h1.1, h2.1⟩
    exact ⟨z, h3.1, ⟨h3.2, h4.1⟩, h4.2⟩

theorem fresh_deep : ∀ᶠ w in fresh F, w.IsDeep F.G ∧ w.D ≤ F.G :=
  mem_fresh.2 ⟨_, ∅, isOpen_univ, fun g h => subset_closure ⟨trivial, h.2⟩, by simp, fun w h1 h2 _ _ _ g hg _ => ⟨h1.smul hg, fun a ha =>
    (mul_mem_cancel_left (inv_mem hg)).1 ((mul_mem_cancel_right hg).1 (h2 (Place.mem_D_smul.1 ha)))⟩⟩

theorem fresh_avoid {X : Set (Place p)} (h : (Place.char '' X).Finite) : ∀ᶠ w in fresh F, ∀ g : 𝔾 p, g • w ∉ X :=
  mem_fresh.2 ⟨_, _, isOpen_univ, fun g h => subset_closure ⟨trivial, h.2⟩, finite_sat h, fun w _ _ _ _ _ g _ k a ha => k ⟨_, ha, by simp⟩⟩

theorem fresh_prime (h : 𝒬 ∈ fresh F) (le : F' ≤ F) : ∀ᶠ w in fresh F', w.prime F.G ⊆ 𝒬 := by
  obtain ⟨A, X, a, b, c, d⟩ := mem_fresh.1 h
  refine mem_fresh.2 ⟨A, _, a, fun g hg => b ⟨le hg.1, hg.2⟩, finite_sat c, ?_⟩
  rintro w h1 h2 φ h3 h4 g hg k _ ⟨g', hg', rfl⟩
  rw [← mul_smul]
  exact d w ⟨h1.1, fun y hy => h1.2 ⟨hy.1, h2 hy.1⟩⟩ (h2.trans le) φ h3 ((Place.Split.isFrob_iff (inf_le_left.trans h2) le).1 h4) _
    (mul_mem hg' (le hg)) fun m => k ⟨_, m, by simp⟩

theorem IsPlain.fresh (h : IsPlain S 𝔭) : ∀ᶠ w in fresh F, ¬ S.Collides 𝔭 w := by
  have cl := (Lev.Sd.isClosed_ker 𝔭).preimage S.toCl.continuous
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 h.prime h.p_mem
  replace cl : IsClosed {g | chi x g = 1} := by convert cl using 1; ext g; exact sub_mem_ker.symm.trans Lev.Sd.character_eq_one_iff_sub_one_mem.symm
  obtain ⟨y, hy, ny⟩ := h.moves
  refine mem_fresh.2 ⟨Subtype.val '' {g | chi x g = 1}ᶜ, ∅, F.K.isOpen.isOpenMap_subtype_val _ cl.isOpen_compl, fun g hg => ?_, by simp, ?_⟩
  · by_cases e : chi x ⟨g, hg.1⟩ = 1
    swap; exact subset_closure ⟨⟨_, e, rfl⟩, hg.2⟩
    refine mem_closure_iff_nhds.2 fun _ h𝒰 => ?_
    obtain ⟨U, hU⟩ := exists_coset h𝒰
    obtain ⟨m, m0, -, hm⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero y
    exact ⟨_, hU _ hm, ⟨⟨g, hg.1⟩ * y ^ m, fun k => ny (sub_mem_ker.2 (chi_eq_one_of_pow m0.ne' (by simpa [e] using k))), rfl⟩,
      (epsKer p).mul_mem hg.2 (pow_mem hy m)⟩
  · rintro w - - _ ⟨φ, hφ, rfl⟩ fr g hg - c
    have := collides_ker.1 c (⟨g, hg⟩ * φ * ⟨g, hg⟩⁻¹) (Place.conj_mem_D_smul.2 fr.mem_D)
    rw [chi_apply, map_mul S.toCl, map_mul S.toCl, map_inv, mul_inv_cancel_comm] at this
    exact hφ this

theorem exists_new (S : F.Lev) {g : F.G} (hg : F.ε g = 1) {𝒰 : Set (𝔾 p)} (h𝒰 : 𝒰 ∈ nhds (g : 𝔾 p)) {X : Set (Place p)}
    (hX : (Place.char '' X).Finite) : ∃ q, IsNew S q ∧ (g : 𝔾 p)⁻¹ * q.φ ∈ ramKer F.G S.set ∧ q.φ ∈ 𝒰 ∧ ∀ a : 𝔾 p, a • q.w ∉ X := by
  obtain ⟨U, hU⟩ := exists_coset h𝒰
  obtain ⟨q, a, b, c, d, e, f, -, k⟩ := chebotarev (S.isLevel.toIsPrimeSet.union (isPrimeSet_primesOf F.G hX)) g.2 (Set.countable_singleton U)
  exact ⟨q, ⟨⟨a, (a.isFrob.isDeep_iff a.moving.not_mem_pPlaces).2 (f.trans hg)⟩, b, c, fun h => d 1 (.inl (by simpa using h))⟩,
    ramKer_mono le_rfl Set.subset_union_left e, by simpa using hU _ (k U rfl).2, fun y h => d y (.inr ⟨_, h, 1, one_mem _, one_smul _ _⟩)⟩

theorem exists_fresh (S : F.Lev) (h : 𝒬 ∈ fresh F) {𝒰 : Set F.G} (h𝒰 : IsOpen 𝒰) (hne : ∃ g ∈ 𝒰, F.ε g = 1) :
    ∃ q, IsNew S q ∧ q.w.prime F.G ⊆ 𝒬 ∧ ∃ g ∈ 𝒰, ↑g = q.φ := by
  obtain ⟨A, X, a, b, c, d⟩ := mem_fresh.1 h
  obtain ⟨g, hg, e⟩ := hne
  have o : IsOpen (Subtype.val '' 𝒰) := F.K.isOpen.isOpenMap_subtype_val _ h𝒰
  obtain ⟨_, ⟨y, hy, rfl⟩, h2⟩ := mem_closure_iff.1 (b ⟨g.2, e⟩) _ o ⟨g, hg, rfl⟩
  obtain ⟨q, n, -, m, k⟩ := exists_new S (g := y) h2.2 ((o.inter a).mem_nhds ⟨⟨y, hy, rfl⟩, h2.1⟩) c
  exact ⟨q, n, fun _ ⟨z, hz, e⟩ => e ▸ d _ n.deep.deep n.one _ m.2 n.deep.isFrob z hz (k z), m.1⟩

theorem HoldsAtLargerLevel.of_self {P} (h : P S le_rfl) : HoldsAtLargerLevel S P := fun _ _ => ⟨S, le_rfl, fun _ a b => (b a).elim, h⟩
theorem HoldsAtLargerLevel.bind {P Q} (h : HoldsAtLargerLevel S P) (h𝒬 : 𝒬 ∈ fresh F)
    (k : ∀ T (hT : S ≤ T), (∀ w ∈ T, w ∉ S → w ∈ 𝒬) → P T hT → HoldsAtLargerLevel T fun V hV => Q V (hT.trans hV)) : HoldsAtLargerLevel S Q := by
  intro ℛ hℛ
  obtain ⟨T, hT, a, b⟩ := h _ (Filter.inter_mem h𝒬 hℛ)
  obtain ⟨V, hV, c, d⟩ := k T hT (fun w x y => (a w x y).1) b ℛ hℛ
  exact ⟨V, _, fun w x y => (em (w ∈ T)).elim (fun z => (a w z y).2) (c w x), d⟩
theorem HoldsAtLargerLevel.mono {P Q} (h : HoldsAtLargerLevel S P) (h𝒬 : 𝒬 ∈ fresh F) (k : ∀ T (hT : S ≤ T), (∀ w ∈ T, w ∉ S → w ∈ 𝒬) → P T hT → Q T hT) :
    HoldsAtLargerLevel S Q := h.bind h𝒬 fun T hT a b => .of_self (k T hT a b)

theorem AuxiliaryPrimeTowers.mem_homs_of_van {η} (h : η ∈ T.homs (ZMod p)) (v : ∀ w ∈ T, w ∉ S → Van η w) : η ∈ S.homs (ZMod p) :=
  have ⟨a, b, c⟩ := T.mem_homs_zmod.1 h
  S.mem_homs_zmod.2 ⟨a, b, fun w hw g hg => (em (w ∈ T)).elim (fun k => v w k hw g (w.I_le_D hg)) fun k => c w k g hg⟩

theorem AuxiliaryPrimeTowers.eq_smul_σ {η : F.G → ZMod p} (h : ∀ a b, η (a * b) = η a + η b) (k : ∀ g, F.ε g = 1 → η g = 0) (S : F.Lev) : ∃ c : ZMod p, η = c • F.σ := by
  obtain ⟨c, hc, su, e, z, -⟩ := F.exists_cyc
  have pw {A : Type} [CommRing A] {f : F.G → A} (h : ∀ a b, f (a * b) = f a + f b) g (n : ℕ) : f (g ^ n) = n * f g := by
    induction n with
    | zero => simpa using h 1 1
    | succ n ih => rw [pow_succ, h, ih]; push_cast; ring
  obtain ⟨u, hu⟩ := su (-1)
  refine ⟨-η u, funext fun g => ?_⟩
  obtain ⟨a, ha⟩ := Lev.Sd.p_dvd (a := ((F.σ g).val : ℤ_[p]) - c g) (by rw [map_sub, map_natCast, e, ZMod.natCast_zmod_val, sub_self])
  obtain ⟨y, rfl⟩ := su a
  have := k (g * u ^ (F.σ g).val * y ^ p) ((z _).1 (by simp only [(hc S).1, pw (hc S).1, hu]; linear_combination -ha))
  simp only [h, pw h, ZMod.natCast_zmod_val, ZMod.natCast_self] at this
  simp only [Pi.smul_apply, smul_eq_mul]; linear_combination this

theorem AuxiliaryPrimeTowers.exists_addAll (S : F.Lev) {ι : Type} [Finite ι] (w : ι → Place p) : ∃ T ≥ S, (∀ i, w i ∈ T) ∧ ∀ v ∈ T, v ∉ S → ∃ i, v ∈ (w i).prime F.G :=
  ⟨⟨_, S.isLevel.union (isPrimeSet_primesOf F.G ((Set.finite_range w).image _))⟩, fun _ => .inl,
    fun i => .inr ⟨_, ⟨i, rfl⟩, Place.mem_prime_self _ _⟩, fun v h n => by obtain ⟨_, ⟨i, rfl⟩, k⟩ := Or.resolve_left h n; exact ⟨i, k⟩⟩

theorem exists_level_above_L1 (S : F.Lev) (h : F' ≤ F) : HoldsAtLargerLevel S fun T _ => (T.above h).L1 := by
  intro 𝒬 h𝒬
  choose q n m g ng e using fun η : {η : (S.above h).homs (ZMod p) // ∃ g, η.1 g ≠ 0 ∧ F'.ε g = 1} =>
    exists_fresh (S.above h) (fresh_prime (Filter.inter_mem h𝒬 fresh_deep) h)
      (isOpen_ne_fun ((Lev.mem_homs_zmod _).1 η.1.2).2.1 (continuous_const (y := 0))) η.2
  obtain ⟨T, le, a, b⟩ := exists_addAll S fun η => (q η).w
  have k v (x : v ∈ T) (y : v ∉ S) := m _ (Place.mem_prime_self _ _) (b v x y).choose_spec
  refine ⟨T, le, fun v x y => (k v x y).1, fun η hη v => eq_smul_σ hη.1 (fun y hy => by_contra fun ny => ?_) (S.above h)⟩
  exact ng ⟨⟨η, mem_homs_of_van hη fun w x y => v w x ((k w x y).2.1.mono h)⟩, y, ny, hy⟩
    (v _ (a _) (n _).deep.deep _ ((e _).symm ▸ (n _).deep.isFrob.mem_D))

end ArtinAllFields.BaseChange₃
