import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.DominantRestriction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.FrobeniusDegreeDensity
open HE
variable {ka : Type} [Field ka] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
theorem fo (g : FractionFieldGaloisGroup A) {x : FractionFieldClosure A} (h : IsOfFinOrder x) : IsOfFinOrder (g x) := (g : FractionFieldClosure A →* FractionFieldClosure A).isOfFinOrder h
omit [Algebra ka A] in
theorem deg_mul {g h : FractionFieldGaloisGroup A} {n m : ℕ} (hg : Deg ka g n) (hh : Deg ka h m) : Deg ka (g * h) (n + m) := fun x hx => by
  rw [AlgEquiv.mul_apply, hh x hx, map_pow, hg x hx, ← pow_mul, pow_add]
omit [Algebra ka A] in
theorem deg_zero {g : FractionFieldGaloisGroup A} : Deg ka g 0 ↔ Geo g := by simp [Deg, Geo]
omit [Algebra ka A] in
theorem deg_pow {g : FractionFieldGaloisGroup A} {n : ℕ} (hg : Deg ka g n) (k : ℕ) : Deg ka (g ^ k) (n * k) := by
  induction k with
  | zero => intro x _; simp
  | succ k ih => rw [pow_succ, mul_add, mul_one]; exact deg_mul ih hg
omit [Algebra ka A] in
theorem geo_of {g h : FractionFieldGaloisGroup A} {n : ℕ} (hg : Deg ka g n) (hh : Deg ka h n) : Geo (g⁻¹ * h) := fun x hx => by
  rw [AlgEquiv.mul_apply, hh x hx, ← hg x hx]; exact g.symm_apply_apply x
variable (A) in
def G0 : Subgroup (FractionFieldGaloisGroup A) where
  carrier := {g | Geo g}
  mul_mem' := fun {a b} ha hb x hx => by rw [AlgEquiv.mul_apply, hb x hx, ha x hx]
  one_mem' := fun _ _ => rfl
  inv_mem' := fun {a} ha x hx => by
    conv_lhs => rw [← ha x hx]
    exact a.symm_apply_apply x
instance : (G0 A).Normal := ⟨fun a ha g x hx => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ha _ (fo _ hx)]; exact g.apply_symm_apply x⟩
theorem lc (x : FractionFieldClosure A) : IsLocallyConstant fun g : FractionFieldGaloisGroup A => g x := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun h => g⁻¹ * h) ⁻¹' (MulAction.stabilizer (FractionFieldGaloisGroup A) x), (stabilizer_isOpen_of_isIntegral x).preimage (by fun_prop), by simp, fun h hh => ?_⟩
  have : g.symm (h x) = x := hh
  exact (AlgEquiv.symm_apply_eq g).1 this
theorem closed (x : FractionFieldClosure A) (S : Set (FractionFieldClosure A)) : IsClosed {g : FractionFieldGaloisGroup A | g x ∈ S} :=
  isOpen_compl_iff.1 (lc x Sᶜ)
theorem closed_G0 : IsClosed (G0 A : Set (FractionFieldGaloisGroup A)) := by
  have : (G0 A : Set (FractionFieldGaloisGroup A)) = ⋂ x, ⋂ _ : IsOfFinOrder x, {g : FractionFieldGaloisGroup A | g x ∈ ({x} : Set _)} := by ext g; simp; rfl
  rw [this]; exact isClosed_iInter fun x => isClosed_iInter fun _ => closed x _
theorem level [Finite ka] (g : FractionFieldGaloisGroup A) (M : ℕ) (hM : 0 < M) : ∃ m, ∀ x : FractionFieldClosure A, x ^ M = 1 → g x = x ^ Nat.card ka ^ m := by
  let S : Set (FractionFieldClosure A) := {x | x ^ M = 1}
  have hS : S.Finite := ((Polynomial.nthRoots M (1 : FractionFieldClosure A)).toFinset.finite_toSet).subset fun x hx => by
    simpa [Polynomial.mem_nthRoots hM, S] using hx
  haveI := hS.to_subtype
  let E := IntermediateField.adjoin ka S
  haveI : FiniteDimensional ka E := IntermediateField.finiteDimensional_adjoin fun x hx =>
    IsIntegral.of_pow hM (by rw [show x ^ M = 1 from hx]; exact isIntegral_one)
  haveI : Finite E := Module.finite_of_finite ka
  haveI := Fintype.ofFinite ka
  let g' : FractionFieldClosure A →ₐ[ka] FractionFieldClosure A := (g.restrictScalars ka : FractionFieldClosure A ≃ₐ[ka] FractionFieldClosure A)
  have hE : E ≤ E.comap g' := IntermediateField.adjoin_le_iff.2 fun x hx =>
    IntermediateField.subset_adjoin ka S (show g' x ^ M = 1 by rw [← map_pow, show x ^ M = 1 from hx, map_one])
  let u : E →ₐ[ka] E := (g'.comp E.val).codRestrict E.toSubalgebra fun x => hE x.2
  obtain ⟨m, hm⟩ := (FiniteField.bijective_frobeniusAlgHom_pow ka E).2 u
  refine ⟨m, fun x hx => ?_⟩
  have := congrArg Subtype.val (DFunLike.congr_fun hm ⟨x, IntermediateField.subset_adjoin ka S hx⟩)
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at this
  rw [Nat.card_eq_fintype_card]
  exact this.symm
theorem dens [Finite ka] {F : FractionFieldGaloisGroup A} {c : ℕ} (hc : 1 ≤ c) (hF : Deg ka F c) (g : FractionFieldGaloisGroup A) :
    ∃ r, r < c ∧ ∃ w, Deg ka w r ∧ ∃ s ∈ closure (Set.range fun k : ℕ => F ^ k), g = w * s := by
  haveI : CompactSpace (FractionFieldGaloisGroup A) := absoluteGaloisCompact_holds _
  let Z : ℕ+ → Set (Fin c × FractionFieldGaloisGroup A) := fun M => {p | p.2 ∈ closure (Set.range fun k : ℕ => F ^ k) ∧
    ∀ x : FractionFieldClosure A, x ^ (M : ℕ) = 1 → g x = p.2 x ^ Nat.card ka ^ (p.1 : ℕ)}
  have hcl : ∀ M, IsClosed (Z M) := fun M => by
    have : Z M = ⋃ r : Fin c, {r} ×ˢ (closure (Set.range fun k : ℕ => F ^ k) ∩ ⋂ x, ⋂ _ : x ^ (M : ℕ) = 1,
      {s : FractionFieldGaloisGroup A | s x ∈ {y | g x = y ^ Nat.card ka ^ (r : ℕ)}}) := by
      ext ⟨r, s⟩; simp [Z]
    rw [this]
    exact isClosed_iUnion_of_finite fun r => isClosed_singleton.prod (isClosed_closure.inter
      (isClosed_iInter fun x => isClosed_iInter fun _ => closed x _))
  obtain ⟨⟨r, s⟩, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z
    (fun a b => ⟨a * b, fun p hp => ⟨hp.1, fun x hx => hp.2 x (by rw [PNat.mul_coe, pow_mul, hx, one_pow])⟩,
      fun p hp => ⟨hp.1, fun x hx => hp.2 x (by rw [PNat.mul_coe, mul_comm, pow_mul, hx, one_pow])⟩⟩)
    (fun M => by
      obtain ⟨m, hm⟩ := level (ka := ka) g M M.2
      refine ⟨(⟨m % c, Nat.mod_lt _ hc⟩, F ^ (m / c)), subset_closure ⟨_, rfl⟩, fun x hx => ?_⟩
      show g x = (F ^ (m / c)) x ^ Nat.card ka ^ (m % c)
      rw [deg_pow hF _ x (isOfFinOrder_iff_pow_eq_one.2 ⟨M, M.2, hx⟩), ← pow_mul, ← pow_add, Nat.div_add_mod, hm x hx])
    (fun M => (hcl M).isCompact) hcl
  rw [Set.mem_iInter] at hp
  refine ⟨r, r.2, g * s⁻¹, fun x hx => ?_, s, (hp 1).1, by simp⟩
  obtain ⟨M, hM, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (fo s⁻¹ hx)
  rw [AlgEquiv.mul_apply, (hp ⟨M, hM⟩).2 _ h]
  congr 1; exact s.apply_symm_apply x
theorem dense [Finite ka] {F : FractionFieldGaloisGroup A} {c : ℕ} (hc : 1 ≤ c) (hF : Deg ka F c) : Dense {g : FractionFieldGaloisGroup A | ∃ n, Deg ka g n} := fun g => by
  obtain ⟨r, -, w, hw, s, hs, rfl⟩ := dens hc hF g
  refine map_mem_closure (f := fun s => w * s) (by fun_prop) hs ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨_, deg_mul hw (deg_pow hF k)⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.FrobeniusDegreeDensity
