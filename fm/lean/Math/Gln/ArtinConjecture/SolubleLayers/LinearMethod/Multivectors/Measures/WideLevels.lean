import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Characters
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
open Filter Topology
namespace ArtinSoluble.L.Multivectors.WideEx
variable {p : ℕ} [hp : Fact p.Prime] (B : Base p) {L : LimitField p} {S T Q : Set (Place p)}

theorem full {ι G : Type} [Fintype ι] [CommGroup G] [TopologicalSpace G] [T1Space G] {K : ι → PField p} [∀ u, FiniteDimensional ℚ_[p] (K u)]
    (π : ∀ u, (K u).fixingSubgroup →ₜ* G)
    (wide : ∀ f : ∀ u, (K u).fixingSubgroup →ₜ* Multiplicative ℤ_[p], ∃ F : G →ₜ* Multiplicative ℤ_[p], ∀ u s, F (π u s) = f u s) :
    Blk.Full fun u => onUnits (π u) := fun l => by
  obtain ⟨n, h⟩ := (eventually_all (l := atTop) (p := fun u (n : ℕ) => ∀ x, ‖(p : ℚ_[p]) ^ n * (l u x).toAdd‖ ≤ 1) |>.2 fun u => by
    obtain ⟨B, h⟩ := Crys.CrystallineBlocks.exists_bound (l u)
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).norm.mul_const B).eventually_le_const (u := 1) (by simp)] with n k x
    grw [norm_mul, h, k]).exists
  have this u : ∃ f : (K u).fixingSubgroup →ₜ* Multiplicative ℤ_[p], ∀ x, ((onUnits f x).toAdd : ℤ_[p]) = (p : ℚ_[p]) ^ n * (l u x).toAdd := by
    obtain ⟨a, c, e⟩ : ∃ a : _ → ℤ_[p], Continuous a ∧ ∀ x, a x = (p : ℚ_[p]) ^ n * (l u x).toAdd :=
      ⟨fun x => ⟨_, h u x⟩, (continuous_const.mul (continuous_toAdd.comp (map_continuous (l u)))).subtype_mk _, fun _ => rfl⟩
    have add x y : a (x * y) = a x + a y := PadicInt.ext (by simp [e, mul_add])
    have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
    obtain ⟨f, k⟩ := onUnits_surjective (K := K u) ⟨.mk' (fun x => Multiplicative.ofAdd (a x)) add, c⟩
    exact ⟨f, k ▸ e⟩
  choose f hf using this
  obtain ⟨L, e⟩ := wide f
  refine ⟨⟨.mk' (fun g => .ofAdd (((p : ℚ_[p]) ^ n)⁻¹ * ((L g).toAdd : ℤ_[p]))) (by simp [mul_add]),
    continuous_ofAdd.comp (continuous_const.mul (continuous_subtype_val.comp (continuous_toAdd.comp (map_continuous L))))⟩, fun u x => ?_⟩
  show ((p : ℚ_[p]) ^ n)⁻¹ * ((L (π u (art _ x))).toAdd : ℤ_[p]) = (l u x).toAdd
  rw [e, ← onUnits_apply, hf, inv_mul_cancel_left₀ (NeZero.ne _)]

theorem exists_inv (L : LimitField p) (g) : ∃ e : ↥((B.place g).D ⊓ L.toSubgroup) →ₜ* (B.fld L g).fixingSubgroup, ∀ x, B.dec g (e x) = x := by
  have (x : ↥((B.place g).D ⊓ L.toSubgroup)) : ∃ s : (B.fld L g).fixingSubgroup, B.dec g s = x :=
    let ⟨s, e⟩ := B.mem_D.1 x.2.1
    ⟨⟨s, (B.fixingSubgroup_fld L g).ge (Set.mem_of_eq_of_mem (s := (L : Set (𝔾 p))) e x.2.2)⟩, e⟩
  choose f e using this
  exact ⟨⟨.mk' f fun x y => Subtype.ext (B.dec_injective g (by simp [e])),
    (((map_continuous (B.dec g)).isClosedEmbedding (B.dec_injective g)).isInducing.comp .subtypeVal).continuous_iff.2
      (continuous_subtype_val.congr fun x => (e x).symm)⟩, e⟩

theorem of_onto (h : Aux.Onto L ℤ_[p] T Q) (hT : pPlaces p ⊆ T) {w} (wT : w ∈ T) (wp : w ∉ pPlaces p) {S₀} (h₀ : S₀ ⊆ S)
    (pS : pPlaces p ⊆ S) (QS : Q ⊆ S) : Wide B S₀ (1 : Fam.Ch L) S := by
  have off {w} (n : w ∉ pPlaces p) (v : B.PrimesAboveP L) : w ∉ (B.place v.emb).prime L := by
    rintro ⟨g, hg, rfl⟩; exact n ((isLevel_pPlaces L.toSubgroup).stable g hg _ (B.place_mem _))
  have key (f : ∀ v : B.PrimesAboveP L, v.K.fixingSubgroup →ₜ* Multiplicative ℤ_[p]) : ∃ F : Cl L.toSubgroup S →ₜ* Multiplicative ℤ_[p],
      (∀ (v : B.PrimesAboveP L) s, F (toCl _ S (B.loc L v.emb s)) = f v s) ∧ ∀ x ∈ L, x ∈ w.D → F (cl L S x) = 1 := by
    choose i hi using exists_inv B L
    obtain ⟨F, a, b, c⟩ := h.exists_char _ (fun _ => hT (B.place_mem _)) (B.isReps L).3 fun v => (f v).comp (i v.emb)
    obtain ⟨G, e⟩ := Aux.exists_cl (S := S) F fun w n => c w (n <| QS ·) (off (n <| pS ·))
    refine ⟨G, fun v s => ?_, fun x m d => (e x m).trans (b w wT (off wp) _ d)⟩
    rw [← cl_coe, e _ (B.loc L v.emb s).2]
    exact (a v (B.loc L v.emb s) (B.mem_D.2 ⟨s, rfl⟩)).trans (congrArg (f v) (Subtype.ext (B.dec_injective _ (hi _ _))))
  obtain ⟨φ, hφ⟩ := w.exists_isFrob L
  obtain ⟨l, e⟩ : ∃ l : Cl L.toSubgroup S →ₜ* Multiplicative ℤ_[p], l (cl L S φ) = .ofAdd 1 := by
    obtain ⟨F, e⟩ := h.frob_basis (fun _ : Unit => w) _ (fun _ => hφ) (fun _ => wT) (fun _ _ _ _ _ => rfl) QS
    exact ⟨(Aux.mulHom (Pi.evalAddMonoidHom (fun _ : Unit => ℤ_[p]) ()) (continuous_apply ())).comp F, congrFun (e ()) ()⟩
  obtain ⟨F, a, b⟩ := key fun v => l.comp ((toCl _ S).comp (B.loc L v.emb))
  refine ⟨h₀, fun _ _ _ _ => rfl, full _ fun f => (key f).imp fun _ => And.left, l⁻¹ * F, fun z => ?_,
    fun v u => inv_mul_eq_one.2 (a v _).symm⟩
  rw [inv_mul_eq_one.1 z, b φ hφ.mem hφ.mem_D] at e
  exact zero_ne_one (α := ℤ_[p]) e

theorem exists_wide (h2 : p ≠ 2) (cx : TotallyComplex L.toSubgroup) {𝒜} (op : IsOpen 𝒜) (rich : Aux.Rich L.toSubgroup 𝒜) :
    ∃ Q, IsPrimeSet L.toSubgroup Q ∧ (∀ w ∈ Q, ∃ v : Place p, w ∈ v.prime L ∧ v ∉ pPlaces p ∧ ∃ g ∈ v.D, g ∈ 𝒜) ∧
      ∀ S₀ S, S₀ ⊆ S → pPlaces p ⊆ S → Q ⊆ S → Wide B S₀ (1 : Fam.Ch L) S := by
  obtain ⟨w, wp⟩ : ∃ w, w ∉ pPlaces p :=
    let ⟨_, h, _⟩ := chebotarev (K := L) (isLevel_pPlaces _).1 (one_mem _) Set.countable_empty
    ⟨_, h.moving.not_mem_pPlaces⟩
  obtain ⟨Q, aux, -, h⟩ := Aux.exists_onto h2 cx ((isLevel_pPlaces _).union (w.isPrimeSet_prime L.toSubgroup)) rich
  refine ⟨Q, aux.primeSet, fun v m => ?_, fun _ _ => of_onto B h Set.subset_union_left (.inr ⟨1, one_mem _, one_smul _ w⟩) wp⟩
  obtain ⟨q, qQ, pr, ov, -, -, fr⟩ := aux.frob v m
  exact ⟨q.w, pr, fun e => aux.avoid _ qQ 1 (.inl (by rwa [one_smul])), _, ov.isFrob.mem_D, fr op⟩

end ArtinSoluble.L.Multivectors.WideEx
