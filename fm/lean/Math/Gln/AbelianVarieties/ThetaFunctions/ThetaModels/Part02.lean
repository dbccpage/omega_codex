import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Defs
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.PeriodLattice

namespace ConjugateThetaModels

open Five TorusPolarisation ThetaAlgebraization AnalyticThetaSeries.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : Fld} [NumberField M] {E : ℚ → Qb} {θ : RationalVectorPair n → Qb}
  {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)} {e : Qb →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RationalVectorPair n)} {R : Finset (RationalVectorPair n)} {F : V n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure HyperbolicPairs (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  uu : ∀ i j, β (u i) (u j) = 0
  vv : ∀ i j, β (v i) (v j) = 0
  uv : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem HyperbolicPairs.ind (alt : ∀ x y, β x y = -β y x) (G : HyperbolicPairs β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.vv, G.uv] using congrArg (fun x => β x (v i)) ha
  · simpa [G.uu, G.uv] using congrArg (β (u i)) ha

theorem HyperbolicPairs.step (alt : ∀ x y, β x y = -β y x) (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : HyperbolicPairs β Λ u v) {w : W} (hΛ : w ∈ Λ)
    (hw : T.symplecticComplementProj β u v w ≠ 0) : ∃ u' v' : Option κ → W, HyperbolicPairs β Λ u' v' := by
  have vu : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.uv]; split_ifs <;> simp
  have orth : ∀ w j, β (T.symplecticComplementProj β u v w) (u j) = 0 ∧ β (T.symplecticComplementProj β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [T.symplecticComplementProj, LinearMap.sum_apply, G.uu, G.vv, G.uv, vu]
  have sm : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, T.symplecticComplementProj β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => sm hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => sm hw (G.mem i).1 (G.mem i).2))
  have hx := orth w
  have hx' := mem w hΛ
  generalize T.symplecticComplementProj β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, y1, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := orth y
  have a : β x (T.symplecticComplementProj β u v y) = d := by simp [T.symplecticComplementProj, hx, y2]
  have hy' := mem y y1
  generalize T.symplecticComplementProj β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have sw : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, sw hx, G.uu]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, sw hy, G.vv]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, sw hy, G.uv]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem thetaModel_full [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      HyperbolicPairs β Λ u v ∧ ∀ w ∈ Λ, T.symplecticComplementProj β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      HyperbolicPairs β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.step alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.ind alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def tmb (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (RationalVectorPair n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def tmβ (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (RationalVectorPair n) :=
  LinearMap.mk₂ ℚ sy (fun _ _ _ => by simp [sy]; ring) (fun _ _ _ => by simp [sy]; ring)
    (fun _ _ _ => by simp [sy]; ring) fun _ _ _ => by simp [sy]; ring

omit [DecidableEq n] in
theorem tmb_repr (a : RationalVectorPair n) : ∀ i, (tmb n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [tmb]

theorem sy_tmb (a : RationalVectorPair n) (i : n) :
    sy a (tmb n (.inr i)) = a.1 i ∧ sy a (tmb n (.inl i)) = -a.2 i := by
  simp [tmb, sy, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem thetaModelForm_antisymm (a b : RationalVectorPair n) : tmβ n a b = -tmβ n b a := by
  simp [tmβ, sy, dotProduct_comm]

omit [DecidableEq n] in
theorem mem_La_iff_repr_int {a : RationalVectorPair n} : a ∈ IntegralVectors₂ n ↔ ∀ i, ∃ z : ℤ, (tmb n).repr a i = z := by
  simp [IntegralVectors₂, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, tmb_repr,
    eq_comm]

theorem tmb_mem_lattice (i) : tmb n i ∈ IntegralVectors₂ n := mem_La_iff_repr_int.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem exists_int_sy_of_mem_lattice {a b : RationalVectorPair n} (ha : a ∈ IntegralVectors₂ n) (hb : b ∈ IntegralVectors₂ n) : ∃ z : ℤ, sy a b = z := by
  choose x hx using mem_La_iff_repr_int.1 ha
  choose y hy using mem_La_iff_repr_int.1 hb
  simp only [tmb_repr] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [sy, dotProduct, ← hx, ← hy]

theorem eq_zero_of_sy_basis_eq_zero {ι : Type} (v : Module.Basis ι ℚ (RationalVectorPair n)) {a : RationalVectorPair n} (h : ∀ i, sy (v i) a = 0) :
    a = 0 := by
  have : (tmβ n).flip a = 0 := v.ext h
  have k := fun i => (thetaModelForm_antisymm a (tmb n i)).trans (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (sy_tmb a i).1.symm.trans ((k _).trans neg_zero))
    (funext fun i => neg_eq_zero.1 ((sy_tmb a i).2.symm.trans ((k _).trans neg_zero)))

end ConjugateThetaModels
