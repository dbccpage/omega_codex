import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Th
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (frob)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev unif)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}
  {R G H : Type} [CommRing R] [IsCNL R] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
open Iwasawa

theorem exists_meas [∀ U : OpenSubgroup G, Fintype (G ⧸ U.toSubgroup)] (a : ∀ U : OpenSubgroup G, G ⧸ U.toSubgroup → ℤ → R)
    (tail : ∀ U g (e : ℕ), ∀ᶠ k in atBot, a U g k ∈ maximalIdeal R ^ e)
    (add : ∀ (U V : OpenSubgroup G) (s : Finset (G ⧸ U.toSubgroup)) (g : G ⧸ V.toSubgroup) k, (∀ x : G, ↑x ∈ s ↔ ↑x = g) → a V g k = ∑ x ∈ s, a U x k) :
    ∃ θ : 𝔸 R G, ∀ U (g : G) k, co θ U g k = a U g k := by
  choose b e using fun U g => 𝕆.exists_iff.2 (tail U g)
  refine ⟨.mk (fun U => ∑ x, .single x (b U x)) fun U V h => ?_, fun U g k => by simp [co, Finsupp.single_apply, e]⟩
  let π := QuotientGroup.map U.toSubgroup V.toSubgroup (.id G) h
  have (x : G ⧸ U.toSubgroup) (c : 𝕆 R) : transition _ h (.single x c) = .single (π x) c := QuotientGroup.induction_on x fun _ => transition_single _ h _ _
  have sum (g : G ⧸ V.toSubgroup) : ∑ x with π x = g, b U x = b V g := 𝕆.ext fun k => (map_sum (𝕆.isLinear_coeff k).mk' _ _).trans (by
    rw [e, add U V {x | π x = g} g k fun x => by rw [Finset.mem_filter_univ]; rfl]; exact Finset.sum_congr rfl fun _ _ => e _ _ _)
  ext g : 2
  simpa [this, Finsupp.single_apply, Finset.sum_filter] using sum g

theorem coeff_measureRingMap_eq_map {R' : Type} [CommRing R'] [IsCNL R'] (f : R →+* R') [IsLocalHom f] (θ : 𝔸 R G) (U g k) : co (measureRingMap f θ) U g k = f (co θ U g k) := by
  rw [co, measureRingMap, coeff_proj_mapCoeff, 𝕆.coeff_map, co]

theorem co_push (φ : G →ₜ* H) (θ : 𝔸 R G) (U : OpenSubgroup H) (g k) : co (push _ φ θ) U (φ g) k = co θ (U.comap φ.toMonoidHom φ.continuous) g k := by
  rw [co, co, proj_push φ _ U (mem_of_mem_comap φ U)]; congr 1
  induction proj (U.comap φ.toMonoidHom φ.continuous) θ using Level.induction with
  | add _ _ a b => rw [map_add]; exact congrArg₂ (· + ·) a b
  | single x a =>
    rw [levelMap_single]; simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact if_congr (by rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]; rfl) rfl rfl

theorem co_sum (s : Finset ℕ) (θ : ℕ → 𝔸 R G) (U g k) : co (∑ i ∈ s, θ i) U g k = ∑ i ∈ s, co (θ i) U g k :=
  map_sum (AddMonoidHom.mk' (fun θ : 𝔸 R G => co θ U g k) fun _ _ => (𝕆.isLinear_coeff k).map_add _ _) _ _

theorem co_mul (s : PowerSeries R) (h : G) (θ : 𝔸 R G) (U g k) (e : ℕ) : ∀ᶠ m in atTop,
    co (algebraMap _ _ (𝕆.of R s) * (of _ h * θ)) U g k - ∑ t ∈ .range m, s.coeff t * co θ U (g / h) (k - t) ∈ maximalIdeal R ^ e := by
  have : (proj U (of _ h * θ)).coeff (g : G) = (proj U θ).coeff (g / h : G) := by simp [div_eq_inv_mul]
  simp only [co, coeff_proj_algebraMap_mul, this]
  generalize (proj U θ).coeff (g / h : G) = y
  obtain ⟨b, z⟩ := eventually_atBot.1 (𝕆.exists_iff.1 ⟨y, fun _ => rfl⟩ e)
  filter_upwards [eventually_ge_atTop (k - b).toNat] with m l
  have := 𝕆.coeff_mul (J := maximalIdeal R ^ e) (x := 𝕆.of R s) (y := y) (a := 0) (b := k - (m - 1)) (fun k l => by simp [𝕆.coeff_of, l.not_ge]) (fun i _ => z i (by omega)) k
  simpa [Int.Icc_eq_finset_map, 𝕆.coeff_of] using this

theorem det_expand {A A' : Type} [CommRing A] [Nontrivial A] [CommRing A'] (f : A →+* A') (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (z : A') :
    (1 - z • M.map f).det = ∑ i ∈ .range (n + 2), f (M.charpolyRev.coeff i) * z ^ i := by
  rw [← Polynomial.eval₂_eq_sum_range' f (by rw [← M.reverse_charpoly]; exact (Polynomial.reverse_natDegree_le _).trans_lt (by simp)), Matrix.charpolyRev,
    ← Polynomial.coe_eval₂RingHom, RingHom.map_det, map_sub, map_one]
  congr 2; ext; simp [mul_comm z]

def bin (u : ℤ_[p]ˣ) (t : ℕ) : ℤ_[p] := (PowerSeries.binomialSeries ℤ_[p] (unitLog₂ u).toAdd).coeff t

def low (h : S ≤ T) : T.LevelClassGroup →ₜ* S.LevelClassGroup := Cl.map le_rfl h

theorem low_toCl (h : S ≤ T) (g) : low h (T.toCl g) = S.toCl g := congrArg S.toCl (Subtype.ext (by simp))

variable [PComplete p R] (x : MatRep F.G (Fin (n + 1)) R) (Θ : Sys F R)

def Step (h : S ≤ T) (v : F.Prime) : Prop := ∀ (U : OpenSubgroup S.LevelClassGroup) g k (e : ℕ), ∀ᶠ m in atTop,
  co (Θ T) (U.comap (low h).toMonoidHom (low h).continuous) g k - ∑ i ∈ .range (n + 2), ∑ t ∈ .range m, padicIntHom p R (bin (F.ε (frob v) ^ i) t) *
    ((x (frob v)).charpolyRev.coeff i * co (Θ S) U (low h g / S.toCl (frob v) ^ i) (k - t)) ∈ maximalIdeal R ^ e

theorem det_utw_eq_sum_charpolyRev_coeff {Γ : Type} [Group Γ] (ε : Γ →* ℤ_[p]ˣ) (π : Γ →* G) (x : MatRep Γ (Fin (n + 1)) R) (φ : Γ) : inc R G (1 - universalTwist ε π x φ).det =
    ∑ i ∈ .range (n + 2), algebraMap _ _ (𝕆.of R (.C ((x φ).charpolyRev.coeff i) * (onePow R (unitLog₂ (ε φ ^ i))).1)) * of _ (π φ ^ i) := by
  rw [show universalTwist ε π x φ = (algebraMap _ (𝕀 R G) (onePow R (unitLog₂ (ε φ))).1 * of _ (π φ)) • (x φ).map ((algebraMap (PowerSeries R) (𝕀 R G)).comp PowerSeries.C) by
    ext; simp [universalTwist, MatRep.twist, MatRep.base, MatRep.map, Units.smul_def]; ring, det_expand]
  simp only [inc, map_sum, map_mul, map_pow, RingHom.comp_apply, mapCoeff_algebraMap, mapCoeff_of, mul_pow, mul_assoc, Units.val_pow_eq_pow_val]

variable {x Θ} in
theorem Step.down {h : S ≤ T} {v} (st : Step x Θ h v) (e : T.primes \ S.primes = {v}) : down h (Θ T) = euler x S T * Θ S := by
  suffices ∀ U g k, co (push _ (low h) (Θ T)) U (low h g) k = co (euler x S T * Θ S) U (low h g) k from
    ext_coeff fun U => QuotientGroup.forall_mk.2 (QuotientGroup.forall_mk.2 fun g => 𝕆.ext fun k => by have := this U (T.toCl g) k; rwa [low_toCl] at this)
  refine fun U g k => sub_eq_zero.1 (Adic.eq_zero (maximalIdeal R) fun j => ?_)
  obtain ⟨m, a, b⟩ := ((st U g k j).and ((Finset.range (n + 2)).eventually_all.2 fun i _ =>
    co_mul (.C ((x (frob v)).charpolyRev.coeff i) * (onePow R (unitLog₂ (F.ε (frob v) ^ i))).1) (S.toCl (frob v) ^ i) (Θ S) U (low h g) k j)).exists
  have (u : ℤ_[p]ˣ) (t : ℕ) (c y : R) : (.C c * (onePow R (unitLog₂ u)).1 : PowerSeries R).coeff t * y = padicIntHom p R (bin u t) * (c * y) := by
    rw [PowerSeries.coeff_C_mul, mul_comm c, mul_assoc]; rfl
  have c := sub_mem a (Ideal.sum_mem _ b)
  simp only [this, Finset.sum_sub_distrib, sub_sub_sub_cancel_right] at c
  rw [co_push, euler, eul, e, Finset.prod_singleton, det_utw_eq_sum_charpolyRev_coeff, Finset.sum_mul, co_sum]
  simp only [mul_assoc]; exact c

theorem le_iff : S ≤ T ↔ S.primes ⊆ T.primes :=
  ⟨fun h _ m => T.mem_primes.2 (h (S.mem_primes.1 m)), fun h w m => by simpa using @h (F.prime w) (by simpa)⟩

theorem down_of_steps (h : S ≤ T) (st : ∀ S' T' (l : S' ≤ T') v, S ≤ S' → T' ≤ T → v ∉ S'.primes → T'.primes = insert v S'.primes → Step x Θ l v) :
    down h (Θ T) = euler x S T * Θ S := by
  have sj (T : F.Lev) : Function.Surjective T.toCl := QuotientGroup.mk_surjective
  induction c : T.primes \ S.primes using Finset.induction generalizing S with
  | empty =>
    obtain rfl := h.antisymm (le_iff.2 (Finset.sdiff_eq_empty_iff_subset.1 c))
    rw [euler, eul, c, Finset.prod_empty, map_one, one_mul]
    change push _ (low h) _ = _
    rw [show low h = .id _ from ContinuousMonoidHom.ext ((sj _).forall.2 (low_toCl h)), push_id]
  | insert v s ns ih =>
    obtain ⟨i, j⟩ := Finset.mem_sdiff.1 (c.ge (s.mem_insert_self v))
    obtain ⟨S', e⟩ : ∃ S' : F.Lev, S'.primes = insert v S.primes := ⟨S.add v.place, by rw [S.primes_add, F.prime_place]⟩
    have a : S ≤ S' := le_iff.2 (by simp [e])
    have b : S' ≤ T := le_iff.2 (e ▸ Finset.insert_subset i (le_iff.1 h))
    have e₁ : S'.primes \ S.primes = {v} := by rw [e, Finset.insert_sdiff_cancel j]
    have e₂ : T.primes \ S'.primes = s := by rw [e, Finset.sdiff_insert, c, Finset.erase_insert ns]
    rw [← show down a (down b (Θ T)) = down h (Θ T) from (push_push (low b) (low a) _).trans (congrArg (push _ · _)
      (ContinuousMonoidHom.ext ((sj _).forall.2 fun g => show low a (low b (T.toCl g)) = low h (T.toCl g) by simp only [low_toCl]))),
      ih b (fun _ _ l v k => st _ _ l v (a.trans k)) e₂, map_mul, (st _ _ a v le_rfl b j e).down e₁, ← mul_assoc, mul_comm (down a _)]
    have (y : 𝔸 R S'.LevelClassGroup) : down a y = push _ (low a) y := rfl
    have lo (g) : low a (S'.toCl.toMonoidHom g) = S.toCl.toMonoidHom g := low_toCl a g
    simp only [euler, eul, c, e₁, e₂, Finset.prod_singleton, Finset.prod_insert ns, map_mul, map_prod, det_utw_eq_sum_charpolyRev_coeff, this, map_sum, map_pow, AlgHom.commutes, push_of, lo]

end ArtinAllFields.EF.MC.Th
