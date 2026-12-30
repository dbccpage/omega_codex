import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
import Gln.ArtinConjecture.AllFields.Chains.Syzygy
import Gln.ArtinConjecture.AllFields.Chains.Shapiro
import Gln.ArtinConjecture.AllFields.Chains.CapCommutation
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.AdelicParabolic
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Cx.OfFin
open Ch Ch.Sys Swap Lc
open Shapiro (cosetStabilizer₂)
open Zeta (lat)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ val)
attribute [-simp] Subgroup.coe_subtype
section
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) (S : Set (Pl K))

theorem exists_den (x : Mat K N N) : ∃ c : Kˣ, ∀ i j, (algebraMap K (Af K) c • x) i j ∈ integralFiniteAdeles₈ K := by
  choose a h using fun i : Fin N × Fin N => ArtinSoluble.Z.K.Ad.approx (x i.1 i.2)
  obtain ⟨c, k⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (NumberField.RingOfIntegers K)) a
  refine ⟨.mk0 c.1.1 (fun e => nonZeroDivisors.ne_zero c.2 (Subtype.ext e)), fun i j => ?_⟩
  obtain ⟨y, e⟩ := k (i, j)
  have := add_mem (mul_mem (ArtinSoluble.Z.K.Ad.alg_mem c.1) (h (i, j))) (ArtinSoluble.Z.K.Ad.alg_mem y)
  rwa [show (y : K) = c.1 * a (i, j) from e, map_mul, mul_sub, sub_add_cancel] at this

theorem fixer_den (a : GA K N) : ∃ c : Kˣ, ∀ γ ∈ cosetStabilizer₂ X.emb (lat p N S) a, ∀ v ∉ S, ∀ i j, v.valuation K (c * γ.val i j) ≤ 1 := by
  obtain ⟨a, rfl⟩ : ∃ b, X.nat b = a := ⟨_, X.nat_nat a⟩
  obtain ⟨c, hc⟩ := exists_den a.val
  obtain ⟨e, he⟩ := exists_den a⁻¹.val
  refine ⟨e * c, fun γ m v hv i j => ?_⟩
  have u := nat_mem_cong X (Bd.Md.mem_lat.1 ((Shapiro.mem_fixer _ _).1 m))
  rw [X.nat_part, map_mul X.nat, map_mul X.nat, map_inv, X.nat_nat, show X.nat (X.emb γ) = rat γ from X.nat_nat _] at u
  have mul {x y : Mat K N N} (a : ∀ i j, x i j ∈ integralFiniteAdeles₈ K) (b : ∀ i j, y i j ∈ integralFiniteAdeles₈ K) (i j) : (x * y) i j ∈ integralFiniteAdeles₈ K := sum_mem fun k _ => mul_mem (a i k) (b k j)
  have k : val v _ ≤ 1 := mul (mul hc (Lc.entry_mem_integers_of_mem_cong u)) he i j v
  have q : evG v (a * part Sᶜ (a⁻¹ * rat γ * a) * a⁻¹) = evG v (rat γ) := by simp [hv, mul_assoc]
  have q : val v ((a.val * (part Sᶜ (a⁻¹ * rat γ * a)).val * a⁻¹.val) i j) = val v (algebraMap K (Af K) (γ.val i j)) := by
    first | exact congrArg (fun g => Valued.v (g.val i j)) q | simp only [ArtinSoluble.Z.K.Ad.val_eq]; exact congrArg (fun g => Valued.v (g.val i j)) q
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Valuation.map_mul, q, ArtinSoluble.Z.K.Ad.val_alg] at k
  simpa [mul_assoc] using k

end

theorem exists_bound (N e s D : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K R W : Type) [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W]
    [Module R W] (X : Side p K) S, IsLev p S → IsNilpotent (p : R) → S.ncard ≤ s → deg K ≤ D → ∀ U (π : Submodule R (GA K N → W)) A, IsLevelSubgroup p U → X.IsSupp S A →
    (∀ Δ : Subgroup (GeneralLinearOver K N), Finite Δ → IsPGroup p Δ → ∀ n > (e : ℤ), ExactAt ((X.sys (coef S U π) A).res Δ.subtype).Ch n) →
    ∀ n > (B : ℤ), ExactAt (X.sys (coef S U π) A).Ch n := by
  obtain ⟨b, dim⟩ := hDim_arith N (2 * D) s
  refine ⟨e + b + 2, fun p _ K R W _ _ _ _ _ _ X S lev nil hs hD U π A hU _ h n l x m cl => ?_⟩
  have rk : Module.finrank ℚ K ≤ 2 * D := by
    have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    have : deg K = _ := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    omega
  let Ψ := X.sys (coef S U π) A
  let L := lat p N S
  have v : Ψ.Valid := X.valid_sys
  have ind : Shapiro.IsInd Ψ X.emb L := ⟨v, fun _ _ _ => rfl, fun _ f m => (Bd.Md.coef_lattices (p := p) subset_rfl m).imp fun _ k x => not_imp_comm.1 (k x)⟩
  let Φ (a : GA K N) := within (Ψ.res (cosetStabilizer₂ X.emb L a).subtype) (vanish R W {x : GA K N | (a : _ ⧸ L) ≠ x})
  have own (a : GA K N) (s f) (m : f ∈ (Φ a).sub s) : Shapiro.cut L a f = f := funext fun x => ite_eq_left_iff.2 fun k => (m.2 x k).symm
  have w (a) : (Φ a).Valid := valid_within (v.res _ Subtype.val_injective) fun γ f m x k => m _ fun e => k <| QuotientGroup.eq.2 <| by
    simpa [mul_assoc] using mul_mem ((Shapiro.mem_fixer _ _).1 γ.2) (QuotientGroup.eq.1 e)
  have hι (a) : (Φ a).IsMap Ψ Subtype.val id id := ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, fun _ _ _ _ m => by rwa [List.map_id]⟩
  have hk (a : GA K N) : (Ψ.res (cosetStabilizer₂ X.emb L a).subtype).IsMap (Φ a) id id (Shapiro.cut L a) := by
    refine ⟨fun _ _ => rfl, fun _ _ => .of_comb fun r f _ g _ => funext fun x => ?_, fun γ _ _ f _ => ?_, fun _ _ f m => ⟨?_, fun x k => if_neg k⟩, fun s _ f _ m => ?_⟩
    · by_cases k : (a : _ ⧸ L) = x <;> simp [Shapiro.cut, k]
    · have := ind.cut_act γ.1 a f
      rwa [show X.emb γ.1 • (a : _ ⧸ L) = a from γ.2] at this
    · refine coef_pointwise m (fun x y => if (a : _ ⧸ L) = x then y else 0) (by simp)
        (fun u k x => by rw [QuotientGroup.mk_mul_of_mem (s := L) x (Bd.Md.cong_le_lat (hU.le (hU.part _ u k)))])
        ((Bd.Md.eventually_lat (p := p) (S' := S) a).mono fun t k x => by simp only [QuotientGroup.eq, L, k]) fun x g k => ?_
      simp only [fun y => QuotientGroup.mk_mul_of_mem (s := L) x (Bd.Md.part_mem_lat subset_rfl y)]
      split_ifs; exacts [k, π.zero_mem]
    · rw [List.map_id]; exact fun x k => ite_eq_right_iff.2 fun _ => m x k
  have ex (a) : ExactAt (Φ a).Ch n := by
    refine Syzygy₂.exactAt_of_hDim (e := e) (w a) (dim K rk lev.finite.toFinset (by rwa [← Set.ncard_eq_toFinset_card _ lev.finite]) _ (by simpa using fixer_den X S a))
      (fun Δ _ n l x m cl => ?_) (by exact_mod_cast l)
    let ι := (cosetStabilizer₂ X.emb L a).subtype.comp Δ.subtype
    have inj : Injective ι := Subtype.val_injective.comp Subtype.val_injective
    have i : ((Φ a).res Δ.subtype).IsMap (Ψ.res ι) id id id := ⟨fun _ _ => rfl, (hι a).lin, fun γ => (hι a).eqv γ, (hι a).sub, (hι a).null⟩
    have r : (Ψ.res ι).IsMap ((Φ a).res Δ.subtype) id id (Shapiro.cut L a) := ⟨fun _ _ => rfl, (hk a).lin, fun γ => (hk a).eqv γ, (hk a).sub, (hk a).null⟩
    have hi := i.isHom ((w a).res _ Subtype.val_injective) (v.res ι inj)
    obtain ⟨y, q⟩ := Syzygy₂.exactAt_finite v nil (fun Δ a b => h Δ a b (n + 0) (by omega)) ι inj _ (hi.deg m) (by rw [hi.comm, cl, map_zero])
    refine ⟨_, ((r.isHom (v.res ι inj) ((w a).res _ Subtype.val_injective)).comm y).trans ?_⟩
    rw [q]
    exact Ch.ind' (by simp only [map_zero]) (fun s n f m => by rw [i.map_of m, r.map_of (i.sub s n f m), List.map_id, List.map_id, id, own a s f m])
      (fun x y a b => by simp only [map_add, a, b]) x
  obtain ⟨T, hT⟩ := X.finite_classes hU.isOpen
  obtain ⟨T, r, hr, sum⟩ := ind.exists_split (π := id) (σ := id) (fun _ => rfl) (Φ := Φ) (ι := fun _ => id) (fun a => Shapiro.cut L a)
    ⟨T, fun x => by obtain ⟨γ, u, k, m⟩ := hT x; exact ⟨_, m, γ, by simpa [mul_assoc] using Bd.Md.cong_le_lat (S' := S) (hU.le k)⟩⟩
    w (fun a => ⟨_, hι a⟩) (fun a => ⟨_, hk a⟩) (fun _ _ => id) fun _ _ _ _ => rfl
  choose y q using fun a => ex a (r a x) (by simpa using (hr a).deg m) (by rw [(hr a).comm, cl, map_zero])
  exact ⟨∑ a ∈ T, (Φ a).map Ψ id id (y a), by
    rw [map_sum]; exact .trans (Finset.sum_congr rfl fun a _ => (((hι a).isHom (w a) v).comm _).trans (congrArg _ (q a))) (sum x)⟩

end ArtinAllFields.Cx.OfFin
