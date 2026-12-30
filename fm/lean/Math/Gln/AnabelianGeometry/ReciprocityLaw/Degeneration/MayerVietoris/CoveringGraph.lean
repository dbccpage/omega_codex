import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.MayerVietoris.Classes
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.MayerVietoris.Graphs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Exact
open Module CurveGroupOperations DoubleCoset

variable {G B L : Type} [Group G]

section Cosets
variable {U D : Subgroup G} {I : B → Subgroup G}

variable (U I) in
def coset (b : B) (x : D) : cusps U D I := ⟨(b, doubleCoset x.1 U (I b)), x, x.2, rfl⟩

@[simp] theorem coset_fst (b : B) (x : D) : (coset U I b x).1.1 = b := rfl

theorem coset_eq_iff {b b' : B} {x y : D} :
    coset U I b' y = coset U I b x ↔ b' = b ∧ ∃ u ∈ U, ∃ z ∈ I b, (y : G) = u * x * z :=
  Subtype.ext_iff.trans (cusp_eq_iff.trans (and_congr_right' mem_doubleCoset))

theorem coset_mul (b : B) (x : D) {z : D} (hz : (z : G) ∈ I b) : coset U I b (x * z) = coset U I b x :=
  coset_eq_iff.2 ⟨rfl, 1, U.one_mem, z, hz, by simp⟩

theorem coset_congr (b : B) {x y : D} (h : (x * y⁻¹ : G) ∈ U) : coset U I b x = coset U I b y :=
  coset_eq_iff.2 ⟨rfl, _, h, 1, one_mem _, by simp⟩

def rep (c : cusps U D I) : D := ⟨c.2.choose, c.2.choose_spec.1⟩

theorem coset_rep (c : cusps U D I) : coset U I c.1.1 (rep c) = c :=
  Subtype.ext (Prod.ext rfl c.2.choose_spec.2.symm)

theorem exists_coset (c : cusps U D I) : ∃ b x, c = coset U I b x := ⟨_, _, (coset_rep c).symm⟩

variable (U I) in
theorem rep_coset (b : B) (x : D) : ∃ u ∈ U, ∃ z ∈ I b, (rep (coset U I b x) : G) = u * x * z :=
  (coset_eq_iff.1 (coset_rep (coset U I b x))).2

variable (U D I) in
def cuspsEquiv : cusps U D I ≃ Σ b, doubleCosets U D (I b) :=
  Equiv.subtypeProdEquivSigmaSubtype fun b s => s ∈ doubleCosets U D (I b)

variable [TopologicalSpace G]

class IsGaloisCover (U D : Subgroup G) : Prop where
  isOpenIn : IsOpenIn U D
  conj_mem : ∀ x ∈ D, ∀ u ∈ U, x * u * x⁻¹ ∈ U
  ne_zero : U.relIndex D ≠ 0

instance instIsGaloisCover : IsGaloisCover D D :=
  ⟨⟨le_rfl, by simp⟩, fun _ hx _ hu => mul_mem (mul_mem hx hu) (inv_mem hx), by simp⟩

variable [hU : IsGaloisCover U D]

theorem IsGaloisCover.normal : (U.subgroupOf D).Normal := ⟨fun n hn g => hU.conj_mem g g.2 n hn⟩

theorem IsGaloisCover.conjugate_eq (x : D) : conjugate (x : G) U = U := Subgroup.ext fun z =>
  ⟨fun h => by simpa [mul_assoc] using hU.conj_mem x x.2 _ h, hU.conj_mem _ (inv_mem x.2) z⟩

theorem IsGaloisCover.inf [IsTopologicalGroup G] {J : Subgroup G} (h : J ≤ D) :
    IsGaloisCover (U ⊓ J) J :=
  ⟨isOpenIn_iff.2 ⟨inf_le_right, (isOpenIn_iff.1 hU.isOpenIn).2.mono fun _ hx hJ => ⟨hx (h hJ), hJ⟩⟩,
    fun x hx u hu => ⟨hU.conj_mem x (h hx) u hu.1, J.mul_mem (J.mul_mem hx hu.2) (inv_mem hx)⟩,
    (U.inf_relIndex_right J).trans_ne (mt (Subgroup.relIndex_eq_zero_of_le_right h) hU.ne_zero)⟩

scoped instance instFintypeElemProdSetCuspsOfFinite [Finite B] : Fintype (cusps U D I) :=
  have := fun b => (finite_doubleCosets hU.ne_zero (I b)).to_subtype
  have := Finite.of_equiv _ (cuspsEquiv U D I).symm
  .ofFinite _

theorem sum_cusps [Fintype B] (a : B → ℤ) :
    ∑ c : cusps U D I, a c.1.1 = ∑ b, (doubleCosets U D (I b)).ncard * a b := by
  have := fun b => (finite_doubleCosets hU.ne_zero (I b)).fintype
  rw [Fintype.sum_equiv (cuspsEquiv U D I) (fun c => a c.1.1) (fun c => a c.1) fun _ => rfl,
    Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
    Nat.card_coe_set_eq]

theorem ncard_doubleCosets_mul {J : Subgroup G} (h : J ≤ D) :
    (doubleCosets U D J).ncard * U.relIndex J = U.relIndex D := by
  have := hU.normal
  have hr : doubleCosets U D J = Set.range fun d : D => doubleCoset (d : G) U J :=
    Set.Subset.antisymm (fun s ⟨d, hd, h⟩ => ⟨⟨d, hd⟩, h.symm⟩)
      (Set.range_subset_iff.2 fun d => ⟨_, d.2, rfl⟩)
  rw [hr, ncard_range_congr (g := fun d : D => (d : D ⧸ U.subgroupOf D ⊔ J.subgroupOf D)),
    QuotientGroup.mk_surjective.range_eq, Set.ncard_univ, ← Subgroup.relIndex_subgroupOf h,
    ← Subgroup.relIndex_sup_left, mul_comm]
  · exact Subgroup.relIndex_mul_index le_sup_left
  intro x y
  rw [QuotientGroup.eq, Subgroup.mem_sup_of_normal_left]
  refine DoubleCoset.rel_iff.trans ⟨fun ⟨u, hu, z, hz, e⟩ => ?_, fun ⟨u, hu, z, hz, e⟩ => ?_⟩
  · have := hU.conj_mem _ (inv_mem x.2) u hu
    exact ⟨⟨_, hU.isOpenIn.le this⟩, this, ⟨z, h hz⟩, hz, Subtype.ext (by simp [e, mul_assoc])⟩
  · exact ⟨_, hU.conj_mem x x.2 u hu, z, hz, by simp [← mul_eq_of_eq_inv_mul e, mul_assoc]⟩

def translate (g : D) (c : cusps U D I) : cusps U D I := coset U I c.1.1 (g * rep c)

@[simp] theorem translate_coset (g x : D) (b : B) :
    translate g (coset U I b x) = coset U I b (g * x) := by
  obtain ⟨u, hu, z, hz, e⟩ := rep_coset U I b x
  exact coset_eq_iff.2 ⟨rfl, _, hU.conj_mem g g.2 u hu, z, hz, by simp [e, mul_assoc]⟩

theorem card_fixed_translate [Fintype B] (g : D) :
    Nat.card {c : cusps U D I // translate g c = c} = ∑ b, fixedCosets U D (I b) g := by
  let F b := {s : Set G | ∃ x ∈ D, s = doubleCoset x U (I b) ∧ g * x ∈ s}
  have (b : B) : Finite (F b) := ((finite_doubleCosets hU.ne_zero (I b)).subset
    (t := F b) fun s ⟨x, hx, h, _⟩ => ⟨x, hx, h⟩).to_subtype
  have key b (x : D) :
      translate g (coset U I b x) = coset U I b x ↔ (g * x : G) ∈ doubleCoset x.1 U (I b) := by
    simp [coset_eq_iff, mem_doubleCoset]
  refine (Nat.card_congr <| (Equiv.subtypeSubtypeEquivSubtypeExists _ _).trans <|
    (Equiv.subtypeEquivRight ?_).trans <|
    Equiv.subtypeProdEquivSigmaSubtype fun b s => s ∈ F b).trans (Nat.card_sigma (β := fun b => F b))
  rintro ⟨b, s⟩
  constructor
  · rintro ⟨⟨x, hx, rfl : s = doubleCoset x U (I b)⟩, h⟩
    exact ⟨x, hx, rfl, (key b ⟨x, hx⟩).1 h⟩
  · rintro ⟨x, hx, rfl : s = doubleCoset x U (I b), h⟩
    exact ⟨⟨x, hx, rfl⟩, (key b ⟨x, hx⟩).2 h⟩

end Cosets

variable [TopologicalSpace G] [IsTopologicalGroup G] {q : ℕ} [Fact q.Prime]
  {π : G →* LocalGalois q} {P : Subgroup G} {C : L → Subgroup G} {m : ℤ} (S : Skeleton π P C m)
  (U : Subgroup G)

def inertiaGroup (b : S.E × Bool ⊕ L) : Subgroup G := Sum.elim (fun h => S.M h.1) C b ⊓ π.ker

theorem flagGroup_eq (v : S.V) (b) : S.flagGroup v b = conjugate (S.t b : G) (inertiaGroup S b) :=
  conjugate_inf_ker _ _ _

theorem isCurveGroup (v : S.V) : IsCurveGroup (S.vertexGroup v) (S.flagGroup v) (S.weight v) :=
  (S.component v).curve

theorem conj_mem_flagGroup (b) {z : G} (hz : z ∈ inertiaGroup S b) :
    S.t b * z * (S.t b : G)⁻¹ ∈ S.flagGroup (S.vertex b) ⟨b, rfl⟩ := by
  rw [flagGroup_eq]
  simpa [mul_assoc] using hz

theorem conj_mem_vertexGroup (b) {z : G} (hz : z ∈ inertiaGroup S b) :
    S.t b * z * (S.t b : G)⁻¹ ∈ S.vertexGroup (S.vertex b) :=
  (isCurveGroup S _).le _ (conj_mem_flagGroup S b hz)

theorem inertiaGroup_le (b) : inertiaGroup S b ≤ P := fun z hz => by
  have := S.vertex_le _ (conj_mem_vertexGroup S b hz)
  rwa [P.mul_mem_cancel_right (inv_mem (S.t b).2), P.mul_mem_cancel_left (S.t b).2] at this

abbrev Vertex := ↥(cusps U P S.vertexGroup)

abbrev Edge := ↥(cusps U P S.edgeGroup)

def ends (b : Edge S U × Bool) : Vertex S U :=
  coset U _ (S.vertex (.inl (b.1.1.1, b.2))) (rep b.1 * (S.t (.inl (b.1.1.1, b.2)))⁻¹)

@[simp] theorem ends_coset (e : S.E) (x : P) (s : Bool) : ends S U (coset U _ e x, s) =
    coset U _ (S.vertex (.inl (e, s))) (x * (S.t (.inl (e, s)))⁻¹) := by
  obtain ⟨u, hu, z, hz, h⟩ := rep_coset U S.edgeGroup e x
  exact coset_eq_iff.2 ⟨rfl, u, hu, _, conj_mem_vertexGroup S (.inl (e, s)) hz, by simp [h, mul_assoc]⟩

def valence (v : S.V) : ℕ := (cusps (U ⊓ S.vertexGroup v) (S.vertexGroup v) (S.flagGroup v)).ncard

variable [hU : IsGaloisCover U P]

instance isGaloisCover_vertex (v : S.V) : IsGaloisCover (U ⊓ S.vertexGroup v) (S.vertexGroup v) :=
  hU.inf (S.vertex_le v)

theorem eventually_mul_inv_mem (x : P) : ∀ᶠ y : P in nhds x, (y * x⁻¹ : G) ∈ U :=
  (hU.isOpenIn.isOpen.preimage (continuous_id.mul continuous_const (g := fun _ => x⁻¹))).mem_nhds
    (by simp)

theorem connects : Connects (ends S U) Set.univ := by
  intro ψ hψ c c'
  obtain ⟨v, x, rfl⟩ := exists_coset c
  obtain ⟨w, y, rfl⟩ := exists_coset c'
  refine S.connected (fun w y => ψ (coset U _ v x) = ψ (coset U _ w y))
    (fun w => (IsLocallyConstant.iff_eventually_eq _).2 fun y =>
      (eventually_mul_inv_mem U y).mono fun z hz => by rw [coset_congr w hz])
    (fun w y d hd => ?_) (fun e y => Eq.congr_right ?_) v w x y rfl
  · rw [coset_mul (I := S.vertexGroup) w y ⟨hd, S.le_ker d.2⟩]
  · simpa [IsLevel] using hψ (coset U _ e y) trivial

theorem sum_weight :
    ∑ c : Vertex S U, U.relIndex (S.vertexGroup c.1.1) * S.weight c.1.1 = U.relIndex P * m := by
  rw [sum_cusps fun v => U.relIndex (S.vertexGroup v) * S.weight v]
  simp only [← mul_assoc, ← Nat.cast_mul, ncard_doubleCosets_mul (U := U) (S.vertex_le _),
    ← Finset.mul_sum, S.sum_weight]

theorem sum_valence [Finite L] : ∑ c : Vertex S U, (valence S U c.1.1 : ℤ) =
    2 * Nat.card (Edge S U) + (cusps U P fun l => C l ⊓ π.ker).ncard := by
  classical
  have := Fintype.ofFinite L
  have key v b : (doubleCosets U P (S.vertexGroup v)).ncard *
      (doubleCosets (U ⊓ S.vertexGroup v) (S.vertexGroup v) (S.flagGroup v b)).ncard =
      (doubleCosets U P (inertiaGroup S b)).ncard := by
    have hle := (isCurveGroup S v).le b
    have h : (U ⊓ S.vertexGroup v).relIndex (S.flagGroup v b) = U.relIndex (inertiaGroup S b) := by
      rw [← Subgroup.inf_relIndex_right, inf_assoc U, inf_eq_right.2 hle, Subgroup.inf_relIndex_right,
        flagGroup_eq, ← U.relIndex_map_map_of_injective (f := (MulAut.conj (S.t b : G)).toMonoidHom)
          (inertiaGroup S b) (MulEquiv.injective _), ← conjugate_eq_map, ← conjugate_eq_map,
        hU.conjugate_eq]
    refine mul_right_cancel₀
      (mt (Subgroup.relIndex_eq_zero_of_le_right (inertiaGroup_le S b)) hU.ne_zero) ?_
    rw [ncard_doubleCosets_mul (inertiaGroup_le S b), ← h, mul_assoc, ncard_doubleCosets_mul hle,
      Subgroup.inf_relIndex_right, ncard_doubleCosets_mul (S.vertex_le v)]
  rw [sum_cusps fun v => valence S U v, Nat.card_coe_set_eq]
  norm_cast
  simp only [valence, ncard_cusps_eq_sum (isGaloisCover_vertex S U _).ne_zero,
    ncard_cusps_eq_sum hU.ne_zero, Finset.mul_sum, key]
  rw [Fintype.sum_fiberwise S.vertex fun b => (doubleCosets U P (inertiaGroup S b)).ncard]
  simp [Fintype.sum_prod_type, inertiaGroup]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Exact
