import Gln.ArtinConjecture.SolubleLayers.Lagrangians.SecondIdentityFromFirst
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BoundaryAssembly
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.TorusCoordinates
noncomputable section
namespace ArtinSoluble.T.KatzSeriesTwists
open ArtinSoluble.D Z ArtinSoluble.Lines
variable {p : ℕ} [Fact p.Prime] {B : Base p} {F : Flip B} {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {𝒯 : Torus Y L} {ι : Type}
  [Fintype ι] [DecidableEq ι] {T : Set (Place p)} {l : L.G → ℤ_[p]} {q : Marked p}

theorem fixed (L : D.TotallyRealLayer) : IsFixedField L.K.toSubgroup := fun g h => (L.mem_of_Ω (D.K_fixed g h) (D.Ω_fixed g h)).1

theorem hom_θ (h : l ∈ Homs L.K T) {y : 𝔾 p} (hy : y * D.g₀⁻¹ ∈ L.K) {g g' : L.G} (e : y * g * y⁻¹ = g') : l (L.isConj.θ g) = l g' :=
  (Homs.conj h ⟨_, hy⟩ _).symm.trans (congrArg l (Subtype.ext (by rw [← e]; simp [mul_assoc])))

theorem inert (h : Y.IsTestPrime q) : Inert L.K D.g₀ q.w :=
  let ⟨y, d, m, _⟩ := LayerAuxiliary.exists_sq_eq_of_isProbe L h
  ⟨_, inv_mem m, by rw [mul_inv_rev, inv_inv, mul_smul, Place.mem_D.1 (inv_mem d)]⟩

theorem exists_anti (full : 𝒯.Full) {J} (hJ : Y.Probes L J) :
    ∃ x, IsDual L.K 𝒯.S J x ∧ ∀ q ∈ J, ∀ g, x q (L.isConj.θ g) = -x q g := by
  obtain ⟨x, h⟩ := full J hJ
  obtain ⟨c, hc⟩ := (TorusCoord.isUnit_two D.p_ne_two).exists_left_inv
  refine ⟨fun q => c • (x q - x q ∘ L.isConj.θ), ⟨fun q hq => Submodule.smul_mem _ _ (sub_mem (h.tame q hq) ?_), fun q hq => ?_,
    fun q hq z hz => ?_⟩, fun q hq g => ?_⟩ <;> have t := h.tame q hq
  · refine ⟨⟨fun a b => by simp [t.1.1], t.1.2.1.comp (Continuous.subtype_mk (show Continuous fun g : L.G => D.g₀ * g * D.g₀⁻¹ by fun_prop) _),
      fun w hw g hg => t.1.2.2 (D.g₀ • w) (fun k => hw ?_) _ (Place.mem_I_smul.2 (by simpa [mul_assoc] using hg))⟩,
      fun w hw g hg => t.2 (D.g₀ • w) ((isLevel_pPlaces ⊤).stable _ trivial w hw) _ (Place.mem_D_smul.2 (by simpa [mul_assoc] using hg))⟩
    rw [← (𝒯.modulus.level.union (q.w.isPrimeSet_prime _)).stable.smul_mem_iff L.isConj.sq, mul_smul]
    obtain ⟨a, ha, e⟩ := inert (L := L) (hJ.probe q hq)
    exact k.imp (𝒯.modulus.conj _) fun ⟨b, hb, e'⟩ => ⟨_, mul_mem ((L.isConj.conj b).2 hb) ha, by simp [mul_smul, e, e']⟩
  · obtain ⟨y, d, m, ε, -⟩ := LayerAuxiliary.exists_sq_eq_of_isProbe L (hJ.probe q hq)
    have s := LayerAuxiliary.isStd_of_isProbe L (hJ.probe q hq)
    have i : q.τ ∈ q.w.I := s.isTau.1.1
    have : y * q.τ * y⁻¹ * q.τ = y * y⁻¹ := s.moving.tame_injOn
      (q.w.I.mul_mem (Place.mem_D.1 d ▸ Place.mem_I_smul.2 (by simpa [mul_assoc] using i)) i) (by simp) (by
        simp only [q.w.tame_mul, map_mul, map_inv, ε, Place.eps_eq_one_of_mem_I s.moving.not_mem_pPlaces i]; simp; ring)
    change c * (_ - x q _) = 1
    rw [hom_θ t.1 m (g' := (inK _ q.τ)⁻¹) (by simpa [s.coe_τ, eq_inv_iff_mul_eq_one] using this), Homs.inv t.1, h.τ q hq]
    linear_combination hc
  · obtain ⟨y, -, m, -, e⟩ := LayerAuxiliary.exists_sq_eq_of_isProbe L (hJ.probe z hz)
    change c * (_ - x q _) = 0
    rw [hom_θ t.1 m (g' := inK _ z.φ) (by rw [(LayerAuxiliary.isStd_of_isProbe L (hJ.probe z hz)).coe_φ, e]; group), sub_self, mul_zero]
  · change c * (_ - x q _) = -(c * (_ - x q _))
    rw [show L.isConj.θ (L.isConj.θ g) = L.isConj.φ * g * L.isConj.φ⁻¹ from Subtype.ext (by simp [mul_assoc]), Homs.conj t.1]; ring

theorem eq_top_of_basis {H : Subgroup (Multiplicative (ι → ℤ_[p]))} (c : IsClosed (H : Set (Multiplicative (ι → ℤ_[p]))))
    (h : ∀ i, .ofAdd (Pi.single i 1) ∈ H) : H = ⊤ := top_unique fun x _ => by
  change x.toAdd ∈ H.toAddSubgroup'
  rw [pi_eq_sum_univ' x.toAdd]
  exact sum_mem fun i _ => TorusCoord.smul_mem_of_isClosed H.toAddSubgroup' c _ (h i)

variable (F D) in
structure FieldsT : Prop extends F.Fits D where
  two_split : ∀ v : QPlace, v.char = 2 → v.D ≤ B.E.toSubgroup
  r₂ : ∀ L : D.TotallyRealLayer, 8 ∣ Nat.card {σ : 𝔾 p ⧸ L.K.toSubgroup // ¬ OverReal L.K D.g₀ σ.out}

variable (D) in
def HasReal : Prop := ∃ g, g * complexConjugation p * g⁻¹ * D.g₀ ∈ D.K.toSubgroup ⊓ D.Ω

variable (F 𝒯 ι) in
structure Chart where
  fieldCompatibility : FieldsT F D
  m : ℕ
  pos : 0 < m
  mu : ∀ g ∈ L.K, (p : ℤ_[p]) ^ m ∣ ArtinSoluble.eps p g - 1
  Q : ι ↪ Marked p
  testFamilyCondition : Y.Probes L (Finset.univ.map Q)
  x : Marked p → L.G → ℤ_[p]
  dual : IsDual L.K 𝒯.S (Finset.univ.map Q) x
  anti : ∀ q ∈ Finset.univ.map Q, ∀ g, x q (L.isConj.θ g) = -x q g

def half (L : D.TotallyRealLayer) : L.G →ₜ* ℤ_[p]ˣ :=
  ⟨D.sqrtEps.comp (Subgroup.inclusion L.le), (Continuous.of_coeHom_comp (f := D.sqrtEps) D.sqrtEps_spec.2.2).comp (continuous_inclusion L.le)⟩

namespace Chart
variable (c : Chart F 𝒯 ι)

theorem probe (i) : Y.IsTestPrime (c.Q i) := c.testFamilyCondition.probe _ (by simp)
theorem std (i) : IsStd L.K (c.Q i) := LayerAuxiliary.isStd_of_isProbe L (c.probe i)
theorem tame (i) : c.x (c.Q i) ∈ Tame L.K (𝒯.S ∪ (c.Q i).w.prime L.K) := c.dual.tame _ (by simp)
theorem inj (i j) : ∀ g ∈ L.K.toSubgroup, g • (c.Q i).w = (c.Q j).w → i = j := fun g hg e =>
  c.Q.injective (c.testFamilyCondition.distinct _ (by simp) _ (by simp) g hg e)

def γ : L.G →ₜ* Multiplicative (ι → ℤ_[p]) :=
  ⟨.mk' (fun g => .ofAdd fun i => c.x (c.Q i) g) fun a b => congrArg Multiplicative.ofAdd (funext fun i => (c.tame i).1.1 a b),
    continuous_ofAdd.comp (continuous_pi fun i => (c.tame i).1.2.1)⟩

theorem γ_τ (j) (h) : c.γ ⟨(c.Q j).τ, h⟩ = .ofAdd (Pi.single j 1) := congrArg Multiplicative.ofAdd <| funext fun i => by
  rw [← inK_of_mem h]
  obtain rfl | n := eq_or_ne i j
  · simpa using c.dual.τ (c.Q i) (by simp)
  · simpa [n] using Homs.τ (c.tame i).1 (c.std j) fun k => k.elim (𝒯.testPrime_mem_lines (c.probe j)).2.1 fun ⟨g, a, b⟩ => n (c.inj i j g a b)

abbrev X : ArtinSoluble.T.Setting B ι (Multiplicative (ι → ℤ_[p])) where
  seven_le := D.seven_le
  two_split := c.fieldCompatibility.two_split
  m := c.m
  one_le := c.pos
  K := L.K
  le_E g h := (c.fieldCompatibility.E g).1 (D.K_le_E h.1)
  mu := c.mu
  c := D.g₀
  conj_mem g := (L.isConj.conj g).2
  sq := L.isConj.sq
  not_mem := mt (c.fieldCompatibility.E _).2 ZetaCocycleBoundary.g₀_not_mem
  eps_c := by simp [D.eps_g₀]
  r₂ := c.fieldCompatibility.r₂ L
  half := half L
  half_sq _ := D.sqrtEps_spec.1 _
  half_one g := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.sub_mem_ker_iff, map_one]
    exact D.sqrtEps_spec.2.1 _
  S := 𝒯.S
  level := 𝒯.modulus.level
  split w hw := ⟨𝒯.modulus.conj w hw, fun ⟨g, hg, e⟩ => ZetaCocycleBoundary.g₀_not_mem (D.K_le_E ((mul_mem_cancel_left (inv_mem (L.le hg))).1
    (𝒯.modulus.split w hw (Subgroup.mem_inf.2 ⟨Place.mem_D.2 (by rw [mul_smul, ← e, inv_smul_smul]),
      mul_mem (inv_mem (D.K_le_F hg.1)) (D.Ω_galois.1 D.g₀_mem)⟩))))⟩
  q := c.Q
  deep i := (c.std i).1
  inert i := inert (c.probe i)
  distinct i j := fun ⟨g, a, b⟩ => (c.inj j i g a b).symm
  zpFinite := inferInstance
  torsionFree := inferInstance
  γ := c.γ
  surj := c.γ.toMonoidHom.range_eq_top.1 (eq_top_of_basis (isCompact_range c.γ.continuous).isClosed fun i => ⟨_, c.γ_τ i (c.std i).isTau.1.2⟩)
  anti g h e := by rw [show h = L.isConj.θ g from Subtype.ext e]; exact funext fun i => c.anti (c.Q i) (by simp) g
  unr w hw g hg := funext fun i => (c.tame i).1.2.2 w (fun k => hw (k.imp_right fun k => Set.mem_iUnion.2 ⟨i, k⟩)) g hg
  free i := ⟨⟨⟨⟨fun v => .ofAdd (v.toAdd i), rfl⟩, fun _ _ => rfl⟩, continuous_apply (A := fun _ => ℤ_[p]) i⟩,
    (congrFun (c.γ_τ i _) i).trans (Pi.single_eq_same _ _), fun j n => (congrFun (c.γ_τ j _) i).trans (Pi.single_eq_of_ne' (M := fun _ => ℤ_[p]) n _)⟩

theorem τ_eq (i) : c.X.τ i = .ofAdd (Pi.single i 1) := c.γ_τ i _

theorem mem_ker {J : Finset ι} {v : Multiplicative (ι → ℤ_[p])} (h : ∀ i ∈ J, v.toAdd i = 0) : v ∈ c.X.ker J := by
  change v.toAdd ∈ (c.X.ker J).toAddSubgroup'
  rw [pi_eq_sum_univ' v.toAdd]
  refine sum_mem fun i _ => ?_
  by_cases k : i ∈ J
  · rw [h i k, zero_smul]; exact zero_mem _
  · exact TorusCoord.smul_mem_of_isClosed (c.X.ker J).toAddSubgroup' (Subgroup.isClosed_topologicalClosure (G := Multiplicative (ι → ℤ_[p])) _) _
      (Subgroup.le_topologicalClosure (G := Multiplicative (ι → ℤ_[p])) _ (Subgroup.subset_closure ⟨i, k, c.τ_eq i⟩))

theorem taut_eq {J : Finset ι} {a b : L.G} (h : ∀ i ∈ J, c.x (c.Q i) a = c.x (c.Q i) b) : c.X.tautologicalCharacter J a = c.X.tautologicalCharacter J b :=
  QuotientGroup.eq.2 (c.mem_ker fun i hi => neg_add_eq_zero.2 (h i hi))

theorem taut_one {J : Finset ι} {a : L.G} (h : ∀ i ∈ J, c.x (c.Q i) a = 0) : c.X.tautologicalCharacter J a = 1 :=
  (QuotientGroup.eq_one_iff _).2 (c.mem_ker h)

theorem modulus_eq (J : Finset ι) : c.X.modulus J = lev L.K 𝒯.S (J.map c.Q) := by
  ext; simp [Setting.modulus, lev]

theorem level (J : Finset ι) : IsLevel L.K (c.X.modulus J) := c.modulus_eq J ▸ isLevel_lev 𝒯.modulus.level _

theorem tame' {J : Finset ι} {i} (h : i ∈ J) : c.x (c.Q i) ∈ Tame L.K (c.X.modulus J) :=
  c.modulus_eq J ▸ Tame.mono (add_subset_lev (Finset.mem_map_of_mem _ h)) (c.tame i)

theorem unr (J : Finset ι) : UnrOut (c.X.modulus J) (c.X.tautologicalCharacter J) := fun w hw g hg => c.taut_one fun _ h => (c.tame' h).1.2.2 w hw g hg

theorem exists_coord (J : Finset ι) : ∃ f : c.X.Tor J →ₜ* Multiplicative (J → ℤ_[p]),
    ∀ (v : Multiplicative (ι → ℤ_[p])) i, (f v).toAdd i = v.toAdd i := by
  let f : Multiplicative (ι → ℤ_[p]) →ₜ* Multiplicative (J → ℤ_[p]) :=
    ⟨⟨⟨fun v => .ofAdd fun i => v.toAdd i, rfl⟩, fun _ _ => rfl⟩, continuous_pi fun i : J => continuous_apply (A := fun _ => ℤ_[p]) i.1⟩
  exact ⟨⟨QuotientGroup.lift _ f.toMonoidHom (c.X.ker_le f fun i hi => funext fun j =>
    (congrFun (c.τ_eq i) j).trans (Pi.single_eq_of_ne (M := fun _ => ℤ_[p]) (ne_of_mem_of_not_mem j.2 hi) _)), continuous_quot_lift _ f.continuous⟩, fun _ _ => rfl⟩

theorem le_𝔨 (L : D.TotallyRealLayer) : L.K ≤ D.𝔨 := fun _ h => D.le_𝔨 ⟨D.K_le_F h.1, D.K_le_E h.1⟩

theorem flipped (re : HasReal D) (n) : c.X.Flipped F (F.tau n) := by
  obtain ⟨g, h⟩ := re
  have m := (L.mem_of_Ω h.1 h.2).1
  have cc : Qb.conj⁻¹ = Qb.conj := inv_eq_of_mul_eq_one_left (AlgEquiv.ext fun x => Qb.toC.injective (by simp [Qb.toComplex_conj]))
  have cx : complexConjugation p = ofAbsGaloisRat p Qb.conj := rfl
  have m' : D.g₀⁻¹ * (g * complexConjugation p * g⁻¹) ∈ L.K := by simpa only [mul_inv_rev, inv_inv, cx, ← map_inv, cc, mul_assoc] using inv_mem m
  refine ⟨fixed L, fun g h => (c.fieldCompatibility.k g).1 (le_𝔨 L h), ⟨g⁻¹, by simpa [OverReal] using m'⟩, ?_, F.induces_tau n,
    fun w a b => (𝒯.modulus.good w ⟨a, b⟩).2, top_unique fun _ _ => c.mem_ker (by simp), fun w hw g hg => funext fun i => (c.tame i).2 w hw g hg⟩
  simpa [cx, mul_assoc] using mul_mem (F.cm (toAbsoluteGalois p g)) (inv_mem ((c.fieldCompatibility.k _).1 (le_𝔨 L m')))

theorem _root_.ArtinSoluble.T.KatzSeriesTwists.index_eq {M : Subgroup GQ} {K : Subgroup (𝔾 p)} (h : ∀ g, g ∈ K ↔ toAbsoluteGalois p g ∈ M) : K.index = M.index := by
  rw [show K = M.comap (toAbsoluteGalois p).toMonoidHom from Subgroup.ext h]
  exact M.index_comap_of_surjective fun g => ⟨_, toAbsGaloisRat_ofAbsGaloisRat g⟩

theorem r_eq : c.X.r = p * L.K.toSubgroup.relIndex D.E.E := by
  change p * (L.K.toSubgroup.index / 2) = _
  rw [← Subgroup.relIndex_mul_index (K := D.E.E.toSubgroup) (L.le.trans D.K_le_E), index_eq (M := B.E) (K := D.E.E.toSubgroup) c.fieldCompatibility.E, B.index]; simp

theorem d_eq : c.X.d F = p * L.K.toSubgroup.relIndex D.𝔨 := by
  change p * (L.K.toSubgroup.index / _) = _
  rw [← Subgroup.relIndex_mul_index (K := D.𝔨.toSubgroup) (le_𝔨 L), ← index_eq (M := F.k) (K := D.𝔨.toSubgroup) c.fieldCompatibility.k,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)]

end Chart
end ArtinSoluble.T.KatzSeriesTwists
