import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.DeepPoints
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.IdempotentSplitting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArthurParameters.Change.Cusp
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place arch cube Idele)
open scoped AdeleRing Pointwise MatrixGroups ENNReal
variable {ι ι' n R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
open mixedEmbedding (mixedSpace)
variable {F : Type} [Field F] [NumberField F] (f : E →+* F)

theorem height_map (x : Idele E) : height (Units.map (adeleMap f : 𝔸[E] →* 𝔸[F]) x) = height x := by
  obtain ⟨T, cT, unit⟩ := GaussianFoundations.Ideles.exists_compact (K := E)
  obtain ⟨φ, e⟩ : ∃ φ, φ = Units.map (adeleMap f : 𝔸[E] →* 𝔸[F]) := ⟨_, rfl⟩
  have c : Continuous φ := e ▸ Units.continuous_map (isClosedEmbedding_adeleMap f).continuous
  have p (t) : φ (dilate E t) = dilate F t := e ▸ Units.ext (adeleMap_dilate f t)
  have q (a) : φ (GaussianFoundations.Ideles.diag a) = GaussianFoundations.Ideles.diag (Units.map f a) := e ▸ Units.ext (adeleMap_algebraMap f a)
  obtain ⟨r, le⟩ := cT.exists_bound_of_continuousOn ((continuous_height.comp' c).fun_sub continuous_height).continuousOn
  refine e ▸ sub_eq_zero.1 (by_contra fun ne => ?_)
  obtain ⟨k, lt⟩ := exists_lt_nsmul (abs_pos.2 ne) r
  obtain ⟨a, m⟩ := unit ((dilate E (height (x ^ k)))⁻¹ * x ^ k) (by rw [inorm_height]; simp)
  have pow {E : Type} [Field E] [NumberField E] (x : Idele E) : height (x ^ k) = k * height x := by simp [height, mul_div_assoc]
  exact lt.not_ge (by simpa [p, q, pow, neg_add_eq_sub, ← mul_sub] using le _ m)

theorem mapPoints_mem_maximalCompact {k} (m : k ∈ maximalPoints E G) : G.mapPoints (adeleMap f) k ∈ maximalPoints F G := by
  rw [mem_maximalCompact_iff₂] at m ⊢
  refine ⟨?_, fun a b => (adeleMap_mem_integral f).2 (m.2 a b)⟩
  rw [← coe_mapPoints, ← toReal, Norms.toReal_map, toReal, coe_mapPoints, coe_mapPoints]
  exact map_mem_isometries (archMap f).toRingHom (archMap_star f) m.1

theorem alt_map (g) : alt G (G.mapPoints (adeleMap f) g) = alt G g := by
  obtain ⟨k, hk, z, u, hu, rfl⟩ := exists_iwasawa G g
  rw [alt_eq hk z hu, map_mul, map_mul, map_toral, alt_eq (mapPoints_mem_maximalCompact G f hk) _ (map_rad G _ hu)]
  simp only [height_map]

theorem map_split (s) : G.mapPoints (adeleMap f) (split G E s) = split G F s := (map_toral G _ _).trans (congrArg _ (funext fun _ => Units.ext (adeleMap_dilate f _)))

theorem isometry_part [StarRing R] {e : R} (p : star e = e) (q : e * e = e) {X B : Matrix n n R} (h : Xᴴ * B * X = B) : (1 + e • (X - 1))ᴴ * B * (1 + e • (X - 1)) = B := by
  simp [p, q, h, add_mul, mul_add, sub_mul, mul_sub, smul_sub, smul_smul, add_assoc]

theorem piece_mem_maximalCompact {e : 𝔸[E]} (h : IsIdempotentElem e) {k} (m : k ∈ maximalPoints E G) : piece G e k ∈ maximalPoints E G := by
  refine (mem_maximalCompact_iff₂ G).2 ⟨?_, fun a b => ?_⟩
  · have i := h.map arch
    have : star (arch e) = arch e := Prod.ext rfl <| funext fun w => by
      obtain o | o := IsIdempotentElem.iff_eq_zero_or_one.1 (show IsIdempotentElem ((arch e).2 w) from congr(($(i.eq)).2 w)) <;> simp [o]
    have o := mem_isometries.1 ((mem_maximalCompact_iff₂ G).1 m).1
    rw [← coe_mapPoints, map_piece h, mem_isometries, coe_piece i, coe_mapPoints]
    exact isometry_part this i o
  have p : e ∈ GaussianFoundations.Ideles.integral E := GaussianFoundations.Ideles.mem_integral.2 fun v => by
    obtain o | o := IsIdempotentElem.iff_eq_zero_or_one.1 (h.map (GaussianFoundations.Ideles.ev v)) <;> simp [o]
  have one := ((mem_maximalCompact_iff₂ (E := E) G).1 (one_mem _)).2 a b
  rw [coe_piece h]; exact add_mem one (mul_mem p (sub_mem (((mem_maximalCompact_iff₂ G).1 m).2 a b) one))

theorem alt_piece {e : 𝔸[E]} (h : IsIdempotentElem e) (g : G.points 𝔸[E]) : alt G g = alt G (piece G e g) + alt G (piece G (1 - e) g) := funext fun i => by
  obtain ⟨k, hk, z, u, hu, rfl⟩ := exists_iwasawa G g
  have {e : 𝔸[E]} (h : IsIdempotentElem e) : alt G (piece G e (k * toral G z * u)) i = -height (Units.map (partHom h) (z i)) := by
    rw [map_mul, map_mul, piece_toral h, alt_eq (piece_mem_maximalCompact G h hk) _ (piece_rad h hu), Pi.neg_apply]
  rw [alt_eq hk z hu, Pi.add_apply, this h, this h.one_sub, ← neg_add, ← height_mul]
  exact congrArg (-height ·) (Units.ext (show (z i).1 = (1 + e * (z i - 1)) * (1 + (1 - e) * (z i - 1)) by linear_combination ((z i).1 - 1) ^ 2 * h.eq))

theorem alt_add {e : 𝔸[E]} (h : IsIdempotentElem e) {x y : G.points 𝔸[E]} (p : (1 - e) • (x.1.1 - 1) = 0) (q : e • (y.1.1 - 1) = 0) (g) :
    alt G (x * y * g) + alt G g = alt G (x * g) + alt G (y * g) := by
  replace p : piece G (1 - e) x = 1 := Subtype.ext (Units.ext (by rw [coe_piece h.one_sub, p]; simp))
  replace q : piece G e y = 1 := Subtype.ext (Units.ext (by rw [coe_piece h, q]; simp))
  rw [alt_piece G h g, alt_piece G h (x * g), alt_piece G h (y * g), alt_piece G h (x * y * g)]
  simp only [map_mul, p, q, one_mul, mul_one]; abel

variable {G} [Algebra E F] {θ : Gal(F/E)} {m : ℕ} (S : Splitting G θ m)

def factors : (Fin (m + 1) → RealGroup G E) →* G.points 𝔸[F] := (ofReal G F).comp S.toMulEquiv.symm.toMonoidHom

theorem factors_apply (y) : factors S y = ofReal G F (S.toMulEquiv.symm y) := rfl

theorem twist_factors (y) : twist G θ (factors S y) = factors S (y <| · + 1) :=
  Norms.ext_points (S.toMulEquiv.injective (funext fun k => by simp [factors_apply, S.twist])) fun v => by simp [factors_apply, twist, Norms.component_map G rfl]

theorem alt_factors (y g) : alt G (factors S y * g) - alt G g = ∑ k, (alt G (factors S (Pi.mulSingle k (y k)) * g) - alt G g) := by
  obtain ⟨ρ, h⟩ := S.ring
  have zero (ε : Fin (m + 1) → mixedSpace E) (z) {y} (o : ∀ k, ε k = 0 ∨ y k = 1) : GaussianFoundations.Ideles.withArch (ρ.symm ε) z • ((factors S y).1.1 - 1) = 0 :=
    Matrix.ext fun a b => by
      rw [Matrix.smul_apply, Matrix.sub_apply, factors_apply, ofReal_apply, smul_eq_mul]
      refine GaussianFoundations.Ideles.Adele.ext (ρ.injective (funext fun k => ?_)) (by simp)
      obtain o | o := o k <;> simp [← h, o, one_apply, ite_apply]
  suffices ∀ s : Finset _, alt G (factors S (s.piecewise y 1) * g) - alt G g = ∑ k ∈ s, (alt G (factors S (Pi.mulSingle k (y k)) * g) - alt G g) by
    simpa only [Finset.piecewise_univ] using this .univ
  refine Finset.induction (by simp) fun k s no ih => ?_
  have := alt_add G (e := GaussianFoundations.Ideles.withArch (ρ.symm (Pi.single k 1)) 0) (x := factors S (Pi.mulSingle k (y k))) (y := factors S (s.piecewise y 1))
    (GaussianFoundations.Ideles.Adele.ext (ρ.injective (by simp [← Pi.single_mul])) (by simp))
    (.trans (congrArg (· • _) (GaussianFoundations.Ideles.Adele.ext (by simp) (by simp))) (zero (1 - Pi.single k 1) 1 fun j => by by_cases h : j = k <;> simp [h]))
    (zero _ _ fun j => by by_cases h : j = k <;> simp [h, no]) g
  rw [Finset.sum_insert no, ← ih, show (insert k s).piecewise y 1 = Pi.mulSingle k (y k) * s.piecewise y 1 from
    funext fun j => by by_cases h : j = k <;> simp [h, no, Finset.piecewise], map_mul]
  linear_combination this

theorem alt_mean {g γ i} (h : γ ∈ rationalParabolic F G (node C i)) (e : g * γ = twist G θ g) (y) :
    alt G (factors S y * g) i = (m + 1 : ℝ)⁻¹ * ∑ k, alt G (factors S (fun _ => y k) * g) i := by
  have same (k a) : alt G (factors S (Pi.mulSingle k a) * g) i = alt G (factors S (Pi.mulSingle 0 a) * g) i := by
    refine k.induction rfl fun k ih => ?_
    rw [← ih, ← alt_map G (θ : F →+* F), ← twist, map_mul, ← e, ← mul_assoc, alt_mul_of_mem_rationalParabolic h, twist_factors]
    exact congrArg (fun y => alt G (factors S y * g) i) (funext fun j => by simp only [Pi.mulSingle_apply, ← Fin.coeSucc_eq_succ, add_left_inj])
  have key (y) := congrFun (alt_factors S y g) i
  simp only [Pi.sub_apply, Finset.sum_apply, sub_eq_iff_eq_add] at key
  rw [key, Finset.sum_congr rfl fun k _ => key fun _ => y k]
  simp only [same, Finset.sum_const, Finset.sum_add_distrib, ← Finset.smul_sum]
  simp [field]

end ArthurParameters.Change.Cusp
