import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.CommutingAutomorphisms
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
section
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace PolarisedDeformation.hg
variable {l : ℕ} [Fact l.Prime]
structure Gd (H : Subgroup G) (p : ℕ) (ψ : G → (Ol l)ˣ) : Prop where
  hom : IsHom H ψ
  ex : ∀ h ∈ H, ψ h ^ p = 1
  op : ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ h ∈ H, h ∈ U → ψ h = 1

lemma Gd.one_of {H : Subgroup G} {p : ℕ} {ψ : G → (Ol l)ˣ} (h : Gd H p ψ) : ψ 1 = 1 := by
  have := h.hom 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm |> fun e => e

lemma Gd.isCharacter_of_good {H : Subgroup G} {p : ℕ} {ψ : G → (Ol l)ˣ} (h : Gd H p ψ) : TensorProductLifting.IsCh H ψ := by
  refine ⟨h.hom, fun h₀ m => ?_⟩
  obtain ⟨U, o, hU⟩ := h.op
  refine (continuousWithinAt_const (b := ((ψ h₀ : Ol l) : Ql l))).congr_of_eventuallyEq ?_ rfl
  have oo : IsOpen ((fun g => h₀⁻¹ * g) ⁻¹' (U : Set G)) := o.preimage (continuous_const_mul _)
  refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (oo.mem_nhds (by simp [U.one_mem]))) fun g hg => ?_
  have e := h.hom h₀ m _ (mul_mem (inv_mem m) hg.1)
  rw [mul_inv_cancel_left, hU _ (mul_mem (inv_mem m) hg.1) hg.2, mul_one] at e
  show ((ψ g : Ol l) : Ql l) = ((ψ h₀ : Ol l) : Ql l)
  rw [e]

section
variable (H I B : Subgroup G) (p : ℕ)
def ExtendableInertiaCharacters : Subgroup (G → (Ol l)ˣ) where
  carrier := {f | ∃ ψ, Gd H p ψ ∧ ∀ h, f h = if h ∈ I then ψ h else 1}
  one_mem' := ⟨1, ⟨fun _ _ _ _ => by simp, fun _ _ => by simp, ⊤, isOpen_univ, fun _ _ _ => rfl⟩,
    fun h => by simp⟩
  mul_mem' := by
    rintro f f' ⟨ψ, a, b⟩ ⟨ψ', a', b'⟩
    obtain ⟨U, o, hU⟩ := a.op
    obtain ⟨U', o', hU'⟩ := a'.op
    refine ⟨ψ * ψ', ⟨fun x hx y hy => ?_, fun h m => ?_, U ⊓ U', ?_, fun h m hh => ?_⟩, fun h => ?_⟩
    · simp only [Pi.mul_apply, a.hom x hx y hy, a'.hom x hx y hy, mul_mul_mul_comm]
    · rw [Pi.mul_apply, mul_pow, a.ex h m, a'.ex h m, one_mul]
    · exact o.inter o'
    · simp [hU h m hh.1, hU' h m hh.2]
    · simp only [Pi.mul_apply, b, b']; split_ifs <;> simp
  inv_mem' := by
    rintro f ⟨ψ, a, b⟩
    obtain ⟨U, o, hU⟩ := a.op
    refine ⟨ψ⁻¹, ⟨fun x hx y hy => ?_, fun h m => ?_, U, o, fun h m hh => ?_⟩, fun h => ?_⟩
    · simp only [Pi.inv_apply, a.hom x hx y hy, mul_inv]
    · rw [Pi.inv_apply, inv_pow, a.ex h m, inv_one]
    · simp [hU h m hh]
    · simp only [Pi.inv_apply, b]; split_ifs <;> simp
def cj (g : G) : (G → (Ol l)ˣ) →* (G → (Ol l)ˣ) where
  toFun f := fun h => f (g * h * g⁻¹)
  map_one' := rfl
  map_mul' _ _ := rfl
lemma conjChar_apply (g h : G) (f : G → (Ol l)ˣ) : cj g f h = f (g * h * g⁻¹) := rfl
lemma conjChar_conjChar (a b : G) (f : G → (Ol l)ˣ) : cj a (cj b f) = cj (b * a) f := by
  funext h; simp [conjChar_apply, mul_assoc]
lemma conjChar_one (f : G → (Ol l)ˣ) : cj 1 f = f := by funext h; simp [conjChar_apply]
end

structure IsKernelConfiguration {C : Type} [CommGroup C] (H I B : Subgroup G) (ξ : G → C) : Prop where
  IH : I ≤ H
  HB : H ≤ B
  nI : ∀ g ∈ B, ∀ h ∈ I, g * h * g⁻¹ ∈ I
  hξ : IsHom B ξ
  ker : ∀ g ∈ B, ξ g = 1 ↔ g ∈ H
section
variable {H I B : Subgroup G} {p : ℕ} {C : Type} [CommGroup C] {ξ : G → C} (K : IsKernelConfiguration H I B ξ)
include K
lemma IsKernelConfiguration.xi_one : ξ 1 = 1 := by
  have := K.hξ 1 B.one_mem 1 B.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm
lemma IsKernelConfiguration.xi_inv {g : G} (hg : g ∈ B) : ξ g⁻¹ = (ξ g)⁻¹ := by
  have := K.hξ g hg _ (inv_mem hg)
  rw [mul_inv_cancel, K.xi_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm
lemma IsKernelConfiguration.xi_pow {g : G} (hg : g ∈ B) (i : ℕ) : ξ (g ^ i) = ξ g ^ i := by
  induction i with
  | zero => simpa using K.xi_one
  | succ i ih => rw [pow_succ, pow_succ, K.hξ _ (pow_mem hg i) _ hg, ih]
lemma IsKernelConfiguration.nIm {g h : G} (hg : g ∈ B) : g * h * g⁻¹ ∈ I ↔ h ∈ I :=
  ⟨fun m => by simpa [mul_assoc] using K.nI _ (inv_mem hg) _ m, K.nI _ hg _⟩
lemma IsKernelConfiguration.nH {g h : G} (hg : g ∈ B) (hh : h ∈ H) : g * h * g⁻¹ ∈ H := by
  have hb := K.HB hh
  refine (K.ker _ (mul_mem (mul_mem hg hb) (inv_mem hg))).1 ?_
  rw [K.hξ _ (mul_mem hg hb) _ (inv_mem hg), K.hξ _ hg _ hb, (K.ker _ hb).2 hh, K.xi_inv hg]
  simp
lemma IsKernelConfiguration.extendableInertiaCharacters_conj_apply {f : G → (Ol l)ˣ} (hf : f ∈ ExtendableInertiaCharacters H I p) {k : G} (hk : k ∈ H) (y : G) :
    f (k * y * k⁻¹) = f y := by
  obtain ⟨ψ, a, b⟩ := hf
  rw [b, b]
  by_cases m : y ∈ I
  · rw [if_pos ((K.nIm (K.HB hk)).2 m), if_pos m, a.hom _ (mul_mem hk (K.IH m)) _ (inv_mem hk),
      a.hom _ hk _ (K.IH m), mul_right_comm, ← a.hom _ hk _ (inv_mem hk), mul_inv_cancel, a.one_of, one_mul]
  · rw [if_neg (fun e => m ((K.nIm (K.HB hk)).1 e)), if_neg m]
lemma IsKernelConfiguration.cj_eq_of_xi_eq {f : G → (Ol l)ˣ} (hf : f ∈ ExtendableInertiaCharacters H I p) {a b : G} (ha : a ∈ B) (hb : b ∈ B) (e : ξ a = ξ b) :
    cj a f = cj b f := by
  funext h
  have hk : b * a⁻¹ ∈ H := (K.ker _ (mul_mem hb (inv_mem ha))).1 (by
    rw [K.hξ _ hb _ (inv_mem ha), K.xi_inv ha, e, mul_inv_cancel])
  have := K.extendableInertiaCharacters_conj_apply hf hk (a * h * a⁻¹)
  rw [conjChar_apply, conjChar_apply, ← this]
  congr 1; group
lemma IsKernelConfiguration.st {f : G → (Ol l)ˣ} (hf : f ∈ ExtendableInertiaCharacters H I p) {g : G} (hg : g ∈ B) : cj g f ∈ ExtendableInertiaCharacters H I p := by
  obtain ⟨ψ, a, b⟩ := hf
  obtain ⟨U, o, hU⟩ := a.op
  refine ⟨fun h => ψ (g * h * g⁻¹), ⟨fun x hx y hy => ?_, fun h m => a.ex _ (K.nH hg m),
    U.comap (MulAut.conj g).toMonoidHom, o.preimage (show Continuous fun x : G => g * x * g⁻¹ from
      (continuous_mul_const g⁻¹).comp (continuous_const_mul g)),
    fun h m e => hU _ (K.nH hg m) e⟩, fun h => ?_⟩
  · rw [← a.hom _ (K.nH hg hx) _ (K.nH hg hy)]
    congr 1; group
  · rw [conjChar_apply, b]
    simp only [K.nIm hg]
theorem IsKernelConfiguration.distinct [Finite C] {c : ℕ} (hpc : p.Coprime c) (hc : ∀ z : C, z ^ c = 1)
    (faith : ∀ g ∈ B, g ∉ H → ∃ ψ : G → (Ol l)ˣ, Gd H p ψ ∧ ∃ h ∈ I, ψ (g * h * g⁻¹) ≠ ψ h) :
    ∃ ψ : G → (Ol l)ˣ, Gd H p ψ ∧ ∀ g ∈ B, g ∉ H → ∃ h ∈ I, ψ (g * h * g⁻¹) ≠ ψ h := by
  let ι := {g : G // g ∈ B ∧ g ∉ H}
  have := Fintype.ofFinite C
  let pick : C → Finset ι := fun z => if e : ∃ i : ι, ξ i = z then {e.choose} else ∅
  obtain ⟨f, hf, hS⟩ := reg (ExtendableInertiaCharacters H I p : Subgroup (G → (Ol l)ˣ)) hpc (fun w ⟨ψ, a, b⟩ => by
      funext h
      rw [Pi.pow_apply, b]
      split_ifs with m
      · exact a.ex h (K.IH m)
      · simp) (fun i : ι => cj (i : G)) (fun i w hw => K.st hw i.2.1)
    (fun i j w hw => by
      rw [conjChar_conjChar, conjChar_conjChar]
      exact K.cj_eq_of_xi_eq hw (mul_mem j.2.1 i.2.1) (mul_mem i.2.1 j.2.1)
        (by rw [K.hξ _ j.2.1 _ i.2.1, K.hξ _ i.2.1 _ j.2.1, mul_comm]))
    (fun i w hw => by
      have it : ∀ n : ℕ, (cj (i : G))^[n] w = cj ((i : G) ^ n) w := fun n => by
        induction n with
        | zero => simp [conjChar_one]
        | succ n ih => rw [Function.iterate_succ_apply', ih, conjChar_conjChar, pow_succ]
      rw [it, K.cj_eq_of_xi_eq hw (pow_mem i.2.1 c) B.one_mem (by rw [K.xi_pow i.2.1, hc, K.xi_one]), conjChar_one])
    (fun i => by
      obtain ⟨ψ, a, h, hI, ne⟩ := faith i i.2.1 i.2.2
      refine ⟨fun h => if h ∈ I then ψ h else 1, ⟨ψ, a, fun _ => rfl⟩, fun e => ne ?_⟩
      have := congrFun e h
      rw [conjChar_apply] at this
      simpa [K.nIm i.2.1, hI] using this)
    (Finset.univ.biUnion pick)
  obtain ⟨ψ, a, b⟩ := hf
  refine ⟨ψ, a, fun g hg hn => ?_⟩
  have ex : ∃ i : ι, ξ i = ξ g := ⟨⟨g, hg, hn⟩, rfl⟩
  have mem : ex.choose ∈ Finset.univ.biUnion pick :=
    Finset.mem_biUnion.2 ⟨ξ g, Finset.mem_univ _, by simp [pick, ex]⟩
  have := hS _ mem
  rw [K.cj_eq_of_xi_eq ⟨ψ, a, b⟩ ex.choose.2.1 hg ex.choose_spec] at this
  by_contra hno'
  have hno : ∀ h ∈ I, ψ (g * h * g⁻¹) = ψ h := fun h m => by_contra fun e => hno' ⟨h, m, e⟩
  refine this (funext fun h => ?_)
  rw [conjChar_apply, b, b]
  by_cases m : h ∈ I
  · simp [K.nIm hg, m, hno h m]
  · simp [K.nIm hg, m]
end
end PolarisedDeformation.hg
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A
noncomputable section
namespace PolarisedDeformation.hg
lemma root_mem {E : Type*} [Field E] (O : ValuationSubring E) {p : ℕ} (hp : 0 < p) {z : E} (h : z ^ p = 1) :
    z ∈ O := by
  have z0 : z ≠ 0 := fun e => by simp [e, hp.ne'] at h
  rcases O.mem_or_inv_mem z with h1 | h1
  · exact h1
  · have : z = z⁻¹ ^ (p - 1) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [pow_succ] at h
      rw [Nat.add_sub_cancel, inv_pow]
      exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h)
    rw [this]; exact pow_mem h1 _
lemma chT {X : Type} [CommGroup X] (l : ℕ) [Fact l.Prime] {p : ℕ} (hp : 0 < p) (T : Subgroup X) (fi : T.FiniteIndex)
    (hT : ∀ a, a ^ p ∈ T) {b : X} (hb : b ∉ T) :
    ∃ lam : X →* (Ol l)ˣ, (∀ t ∈ T, lam t = 1) ∧ lam b ≠ 1 := by
  have : Finite (X ⧸ T) := Subgroup.finite_quotient_of_finiteIndex
  have : NeZero ((Monoid.exponent (X ⧸ T) : ℕ) : Ql l) :=
    ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite)⟩
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (X ⧸ T) (Ql l)
    (a := (b : X ⧸ T)) (fun e => hb ((QuotientGroup.eq_one_iff _).1 e))
  have hz : ∀ q : X ⧸ T, ((χ q : (Ql l)ˣ) : Ql l) ^ p = 1 := fun q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    have : ((a : X ⧸ T)) ^ p = 1 := by
      rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 (hT a)
    rw [← Units.val_pow_eq_pow_val, ← map_pow, this, map_one, Units.val_one]
  let t : X ⧸ T → (Ol l)ˣ := fun q => ⟨⟨χ q, root_mem _ hp (hz q)⟩, ⟨χ q⁻¹, root_mem _ hp (hz _)⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  let c : X ⧸ T →* (Ol l)ˣ := MonoidHom.mk' t fun a b => Units.ext (Subtype.ext (by simp [t]))
  refine ⟨c.comp (QuotientGroup.mk' T), fun a ha => ?_, fun e => hχ ?_⟩
  · rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 ha, map_one]
  · have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) e
    exact Units.ext (by simpa [c, t] using this)

lemma exists_galoisCharacter_of_local (h : CFT) (x : Pt) {T : Subgroup x.Kˣ} (o : IsOpen (T : Set x.Kˣ)) (fi : T.FiniteIndex)
    {A : Type} [CommGroup A] (lam : x.Kˣ →* A) (hT : ∀ t ∈ T, lam t = 1) :
    ∃ (ψ : x.D →* A) (y : Pt), x.IsLocalExtension y ∧ (∀ g : x.D, (g : G) ∈ y.D → ψ g = 1) ∧
      (∀ g, ∃ a, ψ g = lam a) ∧ ∀ w, ψ (weilGroupInclusion x w) = lam (weilReciprocityMap x w) := by
  obtain ⟨y, ab, e⟩ := (h.le x T).2 ⟨o, fi⟩
  have hp := phi_spec h.lr x
  have A1 := (hp.2 y ab).1
  choose r g' hr hg using (hp.2 y ab).2
  have key : ∀ (a b : x.Kˣ) (g₁ g₂ : x.D), localArtinMap₂ x a = toAb g₁ → localArtinMap₂ x b = toAb g₂ →
      ((g₂⁻¹ * g₁ : x.D) : G) ∈ y.D → lam a = lam b := fun a b g₁ g₂ e1 e2 m => by
    have := (A1 (b⁻¹ * a) (g₂⁻¹ * g₁) (by rw [map_mul, map_inv, e1, e2]; rfl)).1 m
    rw [← e] at this
    have := hT _ this
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  let Nq := y.D.subgroupOf x.D
  have nq : Nq.Normal := ⟨fun b hb a => Subgroup.mem_subgroupOf.2 (by
    have := mul_mem (ab.2 _ a.2 _ b.2) (Subgroup.mem_subgroupOf.1 hb)
    simpa [mul_assoc] using this)⟩
  have q : ∀ g, ((g' g : x.D) : x.D ⧸ Nq) = g := fun g =>
    QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (hg g))
  let ψ₀ : x.D →* A := MonoidHom.mk' (fun g => lam (r g)) fun a b => by
    rw [← map_mul]
    refine key _ _ (g' (a * b)) (g' a * g' b) (hr _) (by rw [map_mul, hr, hr]; rfl)
      (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 ?_))
    rw [QuotientGroup.mk_mul, q, q, q, QuotientGroup.mk_mul]
  refine ⟨ψ₀⁻¹, y, ab.1, fun g m => ?_, fun g => ⟨(r g)⁻¹, by simp [ψ₀]⟩, fun w => ?_⟩
  · have : lam (r g) = lam 1 := key _ _ (g' g) 1 (hr g) (by rw [map_one]; rfl)
      (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (by
        rw [q, ((QuotientGroup.eq_one_iff g).2 (Subgroup.mem_subgroupOf.2 m))]; rfl)))
    simpa [ψ₀] using this
  · have h1 : ψ₀⁻¹ (weilGroupInclusion x w) = ψ₀ (weilGroupInclusion x w)⁻¹ := by simp
    rw [h1]
    exact key _ _ (g' (weilGroupInclusion x w)⁻¹) (weilGroupInclusion x w)⁻¹ (hr _) (localArtinMap_weilReciprocityMap h x w)
      (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (q _).symm))
end PolarisedDeformation.hg
end
end
