import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.UniformOverconvergence.Ideal
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.UniformOverconvergence.CanonicalExpansion
noncomputable section
namespace ArtinSoluble.L.Multivectors.UniformOverconvergence
open Filter Topology Iwasawa IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {G Y Λ P : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (B : E.TameBasis)
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
  [CommRing P] [IsLocalRing P] [IsNoetherianRing P] [PComplete p P] [IsAdicComplete (maximalIdeal P) P]

def co (x : E.𝔸 Λ) (i : B.ι) (n : ℕ) : Iwasawa Λ E.units.D₀ := (E.units.coord Λ rfl).coeff n (B.coeff Λ i x)

theorem co_bij : Function.Bijective fun a : Iwasawa Λ G => co B (algebraMap _ (E.𝔸 Λ) a) := by
  have e (a : Iwasawa Λ G) : co B (algebraMap _ (E.𝔸 Λ) a) = fun i n => PowerSeries.coeff n ((E.units.coord Λ rfl).Φ (B.e Λ a i)) := by
    funext i n
    have := B.coeff_term i a 0
    simp only [pow_zero, mul_one] at this
    rw [co, this, Bdry.Coord.coeff_algebraMap, Bdry.Coord.co_nat]
  simp only [e]
  exact ⟨fun a b h => (B.e Λ).injective (funext fun i => (E.units.coord Λ rfl).Φ.injective (PowerSeries.ext (congrFun₂ h i))),
    fun f => ⟨(B.e Λ).symm fun i => (E.units.coord Λ rfl).Φ.symm (.mk (f i)), by simp⟩⟩

theorem co_add (x y : E.𝔸 Λ) : co B (x + y) = co B x + co B y := by funext i n; simp only [co, Pi.add_apply, AddMonoidHom.map_add]

theorem co_mul (s) (x : E.𝔸 Λ) : co B (algebraMap _ _ (push Λ E.incl (push Λ E.units.incl₀ s)) * x) = fun i n => s * co B x i n := by
  funext i n
  have a := (E.extends_ofD Λ).eq
  have b := Fam.LaurentCoefficients.coeff_mul (E.units.coord Λ rfl)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at a b
  simp only [co, ← a, B.coeff_ofD_mul]
  exact b ..

theorem co_spec (f : Λ →+* P) [IsLocalHom f] (x) : co B (E.spec f x) = fun i n => mapCoeff _ f (co B x i n) := by
  funext i n
  rw [co, B.coeff_spec]
  exact (E.units.coord Λ rfl).coeff_map _ (E.units.extends_spec f) (mapCoeff _ f) (by simp [Edge.T]) (fun s => (push_mapCoeff ..).symm) _ _

variable (Λ) in
theorem exists_pos : ∃ φ : E.𝔸 Λ →+ Iwasawa Λ G, (∀ x, co B (algebraMap _ (E.𝔸 Λ) (φ x)) = co B x) ∧ Keeps (E.I Λ) φ ∧ Keeps (I₀ Λ E) φ := by
  obtain ⟨φ, e⟩ : ∃ φ : E.𝔸 Λ →+ Iwasawa Λ G, ∀ x, co B (algebraMap _ (E.𝔸 Λ) (φ x)) = co B x := by
    choose φ e using fun x : E.𝔸 Λ => (co_bij B).2 (co B x)
    exact ⟨.mk' φ fun x y => (co_bij B).1 (by simp only [RingHom.map_add, co_add, e]), e⟩
  have key {S : Set (Iwasawa Λ G)} (h : ∀ a ∈ S, ∃ s, push Λ E.incl (push Λ E.units.incl₀ s) = a) : Keeps (.span S) φ := by
    refine ⟨fun a => (co_bij B).1 (e _), fun k x m => (Ideal.map_id _).le (map_mem _ (.id _) φ (fun a m x => (co_bij B).1 ?_) k x m)⟩
    obtain ⟨s, rfl⟩ := h a m
    simp only [RingHom.id_apply, RingHom.map_mul, co_mul, e]
  have aug : ∀ a ∈ (of Λ · - 1) '' (E.D₀ : Set G), ∃ s, push Λ E.incl (push Λ E.units.incl₀ s) = a :=
    Set.forall_mem_image.2 fun d m => ⟨of Λ ⟨⟨d, m.1⟩, trivial, m.2⟩ - 1, by simp only [map_sub, map_one, push_of]; rfl⟩
  refine ⟨φ, e, ?_, key (Set.forall_mem_insert.2 ⟨⟨p, by simp⟩, aug⟩)⟩
  have := key (S := algebraMap Λ _ '' maximalIdeal Λ ∪ _) fun a m => m.elim (fun ⟨b, _, e⟩ => ⟨algebraMap Λ _ b, by simpa using e⟩) (aug a)
  rwa [Ideal.span_union] at this

theorem descend [IsDomain Λ] [CharZero Λ] {R : Y → Type} [∀ y, CommRing (R y)] [∀ y, IsDomain (R y)] [∀ y, IsDiscreteValuationRing (R y)]
    [∀ y, CharZero (R y)] [∀ y, PComplete p (R y)] [∀ y, IsAdicComplete (maximalIdeal (R y)) (R y)] (f : ∀ y, Λ →+* R y) [∀ y, IsLocalHom (f y)]
    {e c m : ℕ} (sharp : ∀ k a, (∀ y, (p : R y) ^ (k + e) ∣ f y a) → (p : Λ) ^ k ∣ a) (c0 : 0 < c) {F : E.𝔸 Λ} {b : ∀ y, ℕ → Iwasawa (R y) G}
    (ex : ∀ y, (E.spec (f y) F).HasExp c m (b y)) (mem : ∀ y k, b y k ∈ I₀ _ E ^ k) :
    F.IsOver ∧ ∃ β : ℕ → Iwasawa Λ G, Bdry.HasExp c m (algebraMap (Iwasawa Λ G) _ ↑(p ^ e) * F) (fun k => ((p ^ e : ℕ) : Iwasawa Λ G) * β k) ∧
      ∀ y K, mapCoeff G (f y) (num (E.T Λ ^ c) β K) - num (E.T _ ^ c) (b y) K ∈ I₀ _ E ^ (K + 1) := by
  obtain ⟨B⟩ := E.nonempty_tameBasis
  obtain ⟨φ, hφ, keep, -⟩ := exists_pos Λ B
  obtain ⟨β, hβ⟩ := exists_num (E.T Λ ^ c) fun K => φ (algebraMap _ _ (E.T Λ ^ (c * K + m)) * F)
  have hT (y) (n : ℕ) : mapCoeff G (f y) (E.T Λ ^ n) = E.T _ ^ n := by simp [Edge.T]
  have near (y K) : mapCoeff G (f y) (num (E.T Λ ^ c) β K) - num (E.T _ ^ c) (b y) K ∈ I₀ _ E ^ (K + 1) := by
    obtain ⟨ψ, hψ, -, keep⟩ := exists_pos (R y) B
    have nat (x) : mapCoeff G (f y) (φ x) = ψ (E.spec (f y) x) := (co_bij B).1 (by simp only [hψ, ← (E.extends_spec (f y)).eq, co_spec, hφ])
    rw [hβ, nat, RingHom.map_mul, (E.extends_spec (f y)).eq, hT]
    exact keep.sub_num (le_radical E) (ex y) (mem y) K
  have sm (k) := Ideal.pow_right_mono (I₀_le E) k (mem_of_points E f (sharp k) fun y => mem_of_num _ (hT y c) (near y) (mem y) k)
  refine ⟨(keep.sums c0 hβ).isOver (fun a b h => ext_coeff fun U g => ?_) sm, β, (keep.sums c0 hβ).hasExp sm, near⟩
  replace h := congrArg (fun a => (proj U a).coeff g) h
  simp only [← nsmul_eq_mul, map_nsmul] at h
  exact nsmul_right_injective (NeZero.ne (p ^ e)) h

end ArtinSoluble.L.Multivectors.UniformOverconvergence
