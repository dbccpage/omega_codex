import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.InitialPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Cocycles.Count
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.PrimitiveCocycles
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {R κ : Type} [CommRing R] [Field κ] {s : Seeds D} {Q : Set (Place p)} {ψ ψ₁ ψ₂ : 𝔾 p → R}

abbrev kp (s : Seeds D) : LimitField p := s.F' ⊓ D.E.E

variable (s Q ψ) in
structure IsChar : Prop where
  mul : ∀ g ∈ kp s, ∀ h ∈ kp s, ψ (g * h) = ψ g * ψ h
  cont : IsCont R fun g : (kp s).toSubgroup => ψ g
  anti : ∀ g ∈ kp s, ψ (complexConjugation p * g * (complexConjugation p)⁻¹) * ψ g = 1
  unr : ∀ w ∉ Q, ∀ g ∈ kp s, g ∈ w.I → ψ g = 1
  inert : ∀ w ∈ s.inert, ∀ g ∈ kp s, g ∈ w.D → ψ g = 1

variable (Q ψ₁ ψ₂) in
def IsCls (P P' : D.K.Prime → Prop) (f : R →+* κ) (E : 𝔾 p → R) (z zc : WildPrime D.K → R) : Prop :=
  E 1 = 0 ∧ (∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, E (g * h) = ψ₁ g * E h + E g * ψ₂ h) ∧
  IsCont R (fun g : D.F.toSubgroup => E g.1) ∧ (∀ g ∈ inertiaOff D.K.G Q, E g = 0) ∧
  (∀ g ∈ inertiaOff D.K.G Q, E (complexConjugation p * g * (complexConjugation p)⁻¹) = 0) ∧
  (∀ (v : WildPrime D.K) (g : Dec v.1), E g.1.1 = z v * (ψ₂ g.1.1 - ψ₁ g.1.1)) ∧
  (∀ (v : WildPrime D.K) (g : Dec v.1), E (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * ψ₁ g.1.1 * ψ₂ g.1.1 = zc v * (ψ₁ g.1.1 - ψ₂ g.1.1)) ∧
  (∀ w, P w → P' w → ∃ c, ∀ g : Dec w, E g.1.1 = c * (ψ₂ g.1.1 - ψ₁ g.1.1)) ∧
  (∀ w, P w → P' w → ∃ c, ∀ g : Dec w, E (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * ψ₁ g.1.1 * ψ₂ g.1.1 = c * (ψ₁ g.1.1 - ψ₂ g.1.1)) ∧
  ∀ c, ∃ g ∈ D.Γ, f (E g) ≠ c * f (ψ₁ g - ψ₂ g)

theorem k_le (s : Seeds D) : D.k ≤ kp s := fun _ h => ⟨s.galois.le h.1, h.2⟩

theorem conj_mem_E {x : 𝔾 p} (h : x ∈ D.E.E) (g) : g * x * g⁻¹ ∈ D.E.E := (Subgroup.normal_of_index_eq_two D.E.index_eq).conj_mem x h g

theorem conj_mem_k {g x} (m : g ∈ kp s) (h : x ∈ D.k) : g⁻¹ * x * g ∈ D.k := by
  have : g⁻¹ * x * g⁻¹⁻¹ ∈ D.k := ⟨s.galois.conj_mem _ (inv_mem m).1 _ h.1, conj_mem_E h.2 _⟩
  rwa [inv_inv] at this

theorem inert_tame {w} (m : w ∈ s.inert) : w ∉ pPlaces p := fun h =>
  (s.spec w m).2.2.2.1 ((inf_le_inf_right _ w.I_le_D).trans (s.split w h))

theorem IsChar.isUnit (a : IsChar s Q ψ) {g} (m : g ∈ kp s) : IsUnit (ψ g) := .of_mul_eq_one_right _ (a.anti g m)

def IsChar.hom (a : IsChar s Q ψ) : (kp s).toSubgroup →* Rˣ := .mk' (fun g => (a.isUnit g.2).unit) fun g h => Units.ext (a.mul g g.2 h h.2)

variable (s R) in
theorem exists_char [Algebra R κ] (p0 : (p : κ) = 0) :
    ∃ t : s.F'.toSubgroup → κ, IsCont R t ∧ (∀ g h, t (g * h) = t g + t h) ∧ ∀ g, t g = 0 ↔ g.1 ∈ D.F := by
  let N := D.F.toSubgroup.subgroupOf s.F'
  have : N.Normal := ⟨fun x h g => s.galois.conj_mem g g.2 x h⟩
  have : CharP κ p := (CharP.charP_iff_prime_eq_zero hp.out).2 p0
  have : DiscreteTopology (_ ⧸ N) := QuotientGroup.discreteTopology (D.F.isOpen.preimage continuous_subtype_val)
  have e : _ ⧸ N ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq s.index (by simp)
  refine ⟨fun g => ZMod.castHom dvd_rfl κ (e g).toAdd, .of_isLocallyConstant ((IsLocallyConstant.of_discrete fun g : _ ⧸ N =>
    ZMod.castHom dvd_rfl κ (e g).toAdd).comp_continuous QuotientGroup.continuous_mk), fun g h => ?_, fun g => ?_⟩ <;> beta_reduce
  · rw [QuotientGroup.mk_mul, map_mul, toAdd_mul, map_add]
  · rw [map_eq_zero, toAdd_eq_zero, e.map_eq_one_iff, QuotientGroup.eq_one_iff]; rfl

section
variable {S : Set (Place p)} {𝔮 : Ideal R} {χ : (kp s).toSubgroup →* Rˣ} {g₀ : (kp s).toSubgroup} {E : (kp s).toSubgroup → R}

theorem IsPrim.inert [IsDomain R] [IsCNL R] (p0 : (p : R) = 0) (h : IsPrim S 𝔮 χ g₀ E) {w} (m : w ∈ s.inert)
    (tr : ∀ g : (kp s).toSubgroup, g.1 ∈ w.D → χ g = 1) (g x : (kp s).toSubgroup) (i : x.1 ∈ (g.1 • w).I) (k : x.1 ∈ D.k) : E x = 0 := by
  replace i := Place.mem_I_smul.1 i
  have c := tr (g⁻¹ * x * g) (w.I_le_D i)
  rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm] at c
  suffices E (g⁻¹ * x * g) = 0 by rw [h.conj g, this, c]; simp
  obtain ⟨t, ct, ad, ker⟩ := exists_char R s (κ := FractionRing R) (by rw [← map_natCast (algebraMap R _), p0, map_zero])
  obtain ⟨-, le, -, ram, -⟩ := s.spec w m
  obtain ⟨τ, hτ, n⟩ := SetLike.not_le_iff_exists.1 ram
  let j : Tate.Loc (kp s).toSubgroup w →* s.F'.toSubgroup := Subgroup.inclusion fun _ h => h.2.1
  exact (IsFractionRing.to_map_eq_zero_iff (K := FractionRing R)).1 <| tame_line (R := R) (K := kp s) (by simp [p0]) (inert_tame m)
    (E := fun g => algebraMap R (FractionRing R) (E (Tate.toK g))) (t := fun g => t (j g))
    ((h.cont.algebraMap _).comp (continuous_subtype_val.subtype_mk _)) (ct.comp (continuous_subtype_val.subtype_mk _))
    (fun a b => by rw [map_mul, h.mul, tr _ a.2.1, Units.val_one, one_mul, map_add]) (fun a b => by rw [map_mul, ad])
    (τ := ⟨τ, w.I_le_D hτ.1, hτ.2, le hτ.1⟩) (x := ⟨_, w.I_le_D i, (g⁻¹ * x * g).2⟩) hτ.1 i (mt (ker _).1 n) ((ker _).2 (conj_mem_k g.2 k).1)

theorem IsPrim.on_Γ [pr : 𝔮.IsPrime] (h : IsPrim S 𝔮 χ g₀ E) (m : g₀.1 ∈ D.Γ) (ne : (χ g₀ : R) - 1 ∉ 𝔮) : ∃ g, g.1 ∈ D.Γ ∧ E g ∉ 𝔮 := by
  by_contra! all
  have step (g) (k : E (g⁻¹ * g₀ * g) ∈ 𝔮) : E g ∈ 𝔮 := by
    refine (pr.mem_or_mem ?_).resolve_left ne
    rw [← sub_eq_zero.1 ((h.conj g g₀).symm.trans h.zero)]; exact 𝔮.mul_mem_left _ k
  have k (g : (kp s).toSubgroup) (k : g.1 ∈ D.k) : E g ∈ 𝔮 := step g (all _ (by
    have := D.galois_Γ.conj_mem _ (inv_mem k).1 _ m
    rwa [inv_inv] at this))
  obtain ⟨g, n⟩ := h.ne
  exact n (step g (k _ (conj_mem_k g.2 (D.K_le_k (D.Γ_le_K m)))))
end

omit hp in
theorem exists_extend {K : LimitField p} {f : K.toSubgroup → R} (h : IsCont R f) : ∃ E : 𝔾 p → R, IsCont R E ∧ ∀ g (m : g ∈ K), E g = f ⟨g, m⟩ := by
  classical
  have c : Continuous fun g : 𝔾 p => if g ∈ K then g else 1 :=
    Continuous.if (fun g m => (Set.eq_empty_iff_forall_notMem.1 K.isClopen.frontier_eq g m).elim) continuous_id continuous_const
  exact ⟨_, h.comp (c.subtype_mk fun g => by split_ifs with m; exacts [m, one_mem _]), fun g m => congrArg f (Subtype.ext (if_pos m))⟩

variable [IsDomain R] [IsCNL R] (p0 : (p : R) = 0) (𝔮 : Ideal R) [𝔮.IsPrime] [ValuationRing (Localization.AtPrime 𝔮)]
  (hQ : ArtinSoluble.IsLevel s.F' Q) (a : IsChar s Q ψ₁) (b : IsChar s Q ψ₂)
include p0 hQ a b

theorem exists_core {g₀} (m₀ : g₀ ∈ D.Γ) (ne : ψ₁ g₀ - ψ₂ g₀ ∉ 𝔮) : ∃ E : 𝔾 p → R, E 1 = 0 ∧
    (∀ g ∈ kp s, ∀ h ∈ kp s, E (g * h) = ψ₁ g * E h + E g * ψ₂ h) ∧ IsCont R E ∧ (∀ w ∉ Q, ∀ g ∈ D.k, g ∈ w.I → E g = 0) ∧
    (∀ w ∈ Q, (w ∈ pPlaces p ∨ w ∈ D.all.set ∧ ∃ g ∈ kp s, g ∈ w.D ∧ ψ₁ g - ψ₂ g ∉ 𝔮) → ∃ z, ∀ g ∈ kp s, g ∈ w.D → E g = z * (ψ₂ g - ψ₁ g)) ∧
    E g₀ = 0 ∧ ∃ g ∈ D.Γ, E g ∉ 𝔮 := by
  obtain ⟨χ, hc, hχ⟩ : ∃ χ : (kp s).toSubgroup →* Rˣ, (IsCont R fun g => (χ g : R)) ∧ ∀ g (m : g ∈ kp s), χ ⟨g, m⟩ * ψ₂ g = ψ₁ g :=
    ⟨a.hom * b.hom⁻¹, (a.cont.mul (b.cont.comp continuous_inv)).congr fun g => congr((a.hom g * $(map_inv b.hom g) : Rˣ).1),
      fun g m => Units.inv_mul_cancel_right (ψ₁ g) (b.hom ⟨g, m⟩)⟩
  have one (g : (kp s).toSubgroup) (x : ψ₁ g = 1) (y : ψ₂ g = 1) : χ g = 1 := by simpa [x, y] using hχ g g.2
  have nz (g m) (n : ψ₁ g - ψ₂ g ∉ 𝔮) : (χ ⟨g, m⟩ : R) - 1 ∉ 𝔮 := fun k => n (by rw [← hχ g m, ← sub_one_mul]; exact 𝔮.mul_mem_right _ k)
  have tr (w) (m : w ∈ s.inert) (g : (kp s).toSubgroup) (d : g.1 ∈ w.D) := one g (a.inert w m g g.2 d) (b.inert w m g g.2 d)
  have k₀ := k_le s (D.K_le_k (D.Γ_le_K m₀))
  obtain ⟨e, h, loc⟩ := exists_prim 𝔮 (K := kp s) p0 (D.E.complex.mono inf_le_right)
    ((hQ.mono inf_le_left).union (isPrimeSet_primesOf (kp s).toSubgroup (s.inert.finite_toSet.image _))) hc
    (fun g ⟨w, n, i⟩ => one g (a.unr w (n ∘ .inl) g g.2 i) (b.unr w (n ∘ .inl) g g.2 i)) (I := s.inert)
    (by have : (kp s).toSubgroup.index ≤ _ := Subgroup.index_inf_le (H := s.F'.toSubgroup) (K := D.E.E.toSubgroup)
        have l := s.many
        rw [D.E.index_eq] at this; omega)
    (fun v x w y e => s.apart x y (Place.prime_eq_of_mem (let ⟨g, m, k⟩ := e.le (v.mem_prime_self _); ⟨g, m.1, k⟩)))
    (fun w m => ⟨.inr ⟨w, m, 1, one_mem _, one_smul ..⟩, inert_tame m, fun g d => ⟨tr w m g d, (s.spec w m).2.2.2.2 g ⟨d, g.2.1⟩⟩⟩) ⟨g₀, k₀⟩
  obtain ⟨E, cE, hE⟩ := exists_extend (h.cont.mul b.cont)
  have zero (g m) (k : e ⟨g, m⟩ = 0) : E g = 0 := by rw [hE g m, k, zero_mul]
  refine ⟨E, zero 1 (one_mem _) (show e 1 = 0 by simpa using h.mul 1 1), fun x m y n => ?_, cE, fun w n x m i => zero x (k_le s m) ?_,
    fun w m c => ?_, zero _ _ h.zero, ?_⟩
  · have : e ⟨x * y, mul_mem m n⟩ = _ := h.mul ⟨x, m⟩ ⟨y, n⟩
    rw [hE _ (mul_mem m n), hE x m, hE y n, this, b.mul x m y n, ← hχ x m]; ring
  · by_cases k : w ∈ primesOf (kp s).toSubgroup s.inert
    · obtain ⟨w, k, g, l, rfl⟩ := k
      exact h.inert p0 k (tr w k) ⟨g, l⟩ _ i m
    · exact h.unr _ ⟨w, fun o => o.elim n k, i⟩
  · obtain ⟨z, k⟩ := loc w (.inl m) (c.imp id fun ⟨d, g, m, l, n⟩ => ⟨Setting.Cls.isDeep d _, ⟨g, m⟩, l, nz g m n⟩)
    exact ⟨-z, fun g m d => by rw [hE g m, k _ d, ← hχ g m]; ring⟩
  · obtain ⟨g, m, n⟩ := h.on_Γ m₀ (nz _ _ ne)
    exact ⟨g, m, by rwa [hE g g.2, Ideal.mul_unit_mem_iff_mem _ (b.isUnit g.2)]⟩

theorem exists_class (f : R →+* κ) (hf : ∀ r, f r = 0 ↔ r ∈ 𝔮) (ne : ∃ g ∈ D.Γ, ψ₁ g - ψ₂ g ∉ 𝔮) {P P' : D.K.Prime → Prop}
    (tame : ∀ w, P w → P' w → w.place ∈ Q ∧ w.place ∈ D.all.set ∧ ψ₁ (frob w) - ψ₂ (frob w) ∉ 𝔮) :
    ∃ E z zc, IsCls Q ψ₁ ψ₂ P P' f E z zc := by
  obtain ⟨g₀, m₀, ne⟩ := ne
  obtain ⟨E, one, mul, cont, unr, loc, zero, g₁, m₁, n₁⟩ := exists_core p0 𝔮 hQ a b m₀ ne
  have c := s.galois.le D.c_mem
  have k (g : D.K.G) := k_le s (D.K_le_k g.2)
  have ck (g : D.K.G) : _ ∈ D.k := D.galois_k.conj_mem _ D.c_mem _ (D.K_le_k g.2)
  have fr (v : D.K.Prime) : (frob v).1 ∈ v.place.D := (Classical.epsilon_spec (p := fun g : D.K.G => v.place.IsFrob D.K.G g)
    (let ⟨φ, h⟩ := v.place.exists_isFrob D.K.K; ⟨⟨φ, h.mem⟩, h⟩)).mem_D
  let C (w : D.K.Prime) := w.place ∈ pPlaces p ∨ w.place ∈ Q ∧ w.place ∈ D.all.set ∧ ψ₁ (frob w) - ψ₂ (frob w) ∉ 𝔮
  have mem {w} (h : C w) : w.place ∈ Q := h.elim (hQ.pPlaces_subset ·) (·.1)
  have l₁ (w) (h : C w) : ∃ z, ∀ g : Dec w, E g.1.1 = z * (ψ₂ g.1.1 - ψ₁ g.1.1) :=
    (loc _ (mem h) (h.imp id fun h => ⟨h.2.1, _, k _, fr w, h.2.2⟩)).imp fun z e g => e _ (k _) g.2
  have l₂ (w) (h : C w) : ∃ z, ∀ g : Dec w, E (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * ψ₁ g.1.1 * ψ₂ g.1.1 = z * (ψ₁ g.1.1 - ψ₂ g.1.1) := by
    have e (g : D.K.G) : ψ₁ g - ψ₂ g = -(ψ₁ g * ψ₂ g) * (ψ₁ (complexConjugation p * g * (complexConjugation p)⁻¹) - ψ₂ (complexConjugation p * g * (complexConjugation p)⁻¹)) := by
      linear_combination ψ₂ g * a.anti g (k g) - ψ₁ g * b.anti g (k g)
    refine (loc _ (hQ.stable _ c _ (mem h)) (h.imp Place.smul_mem_pPlaces.2 fun h => ⟨D.all.stable _ D.c_mem _ h.2.1, _, k_le s (ck (frob w)),
      Place.conj_mem_D_smul.2 (fr w), fun m => h.2.2 (by rw [e]; exact 𝔮.mul_mem_left _ m)⟩)).imp fun z h g => ?_
    rw [h _ (k_le s (ck _)) (Place.conj_mem_D_smul.2 g.2), e]; ring
  choose z hz using fun v : WildPrime D.K => l₁ v.1 (.inl v.2)
  choose zc hzc using fun v : WildPrime D.K => l₂ v.1 (.inl v.2)
  refine ⟨E, z, zc, one, fun g m h n => mul g (k_le s m) h (k_le s n), cont.comp continuous_subtype_val,
    fun g ⟨w, n, i⟩ => unr w n g (D.K_le_k g.2) i, fun g ⟨w, n, i⟩ => unr _ (mt (hQ.stable.smul_mem_iff c).1 n) _ (ck g) (Place.conj_mem_I_smul.2 i),
    hz, hzc, fun w x y => l₁ w (.inr (tame w x y)), fun w x y => l₂ w (.inr (tame w x y)), fun c => ?_⟩
  by_cases e : c = 0
  · exact ⟨g₁, m₁, by rwa [e, zero_mul, Ne, hf]⟩
  · exact ⟨g₀, m₀, by rw [zero, map_zero]; exact (mul_ne_zero e (mt (hf _).1 ne)).symm⟩

end ArtinAllFields.EF.LocalAtP.PrimitiveCocycles
