import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.IwasawaProductPrimes.ArcExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinAllFieldsProofs.CompleteLocalDomainArc
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing

section
variable {k A G : Type} [CommRing k] [CommRing A] [CommGroup G] [TopologicalSpace G]

def levSer (U : OpenSubgroup G) : Level (PowerSeries k) U →+* PowerSeries (Level k U) :=
  MonoidAlgebra.liftNCRingHom (PowerSeries.map (algebraMap k (Level k U)))
    (PowerSeries.C.toMonoidHom.comp (MonoidAlgebra.of k (G ⧸ U.toSubgroup))) fun _ _ => .all _ _

theorem coeff_levSer_single (U : OpenSubgroup G) (g : G ⧸ U.toSubgroup) (a : PowerSeries k) (n : ℕ) :
    PowerSeries.coeff n (levSer U (MonoidAlgebra.single g a)) = MonoidAlgebra.single g (PowerSeries.coeff n a) := by
  rw [levSer, MonoidAlgebra.liftNCRingHom_single]
  simp [PowerSeries.coeff_mul_C]

theorem coeff_coeff_levSer (U : OpenSubgroup G) (x : Level (PowerSeries k) U) (n : ℕ) (g : G ⧸ U.toSubgroup) :
    (PowerSeries.coeff n (levSer U x)).coeff g = PowerSeries.coeff n (x.coeff g) := by
  classical
  induction x using Level.induction with
  | single h a =>
    rw [coeff_levSer_single]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  | add x y hx hy => simp [hx, hy]

theorem transition_levSer {U V : OpenSubgroup G} (h : U ≤ V) (x : Level (PowerSeries k) U) (n : ℕ) :
    transition k h (PowerSeries.coeff n (levSer U x)) = PowerSeries.coeff n (levSer V (transition _ h x)) := by
  induction x using Level.induction with
  | single g a => rw [coeff_levSer_single, transition_single, transition_single, coeff_levSer_single]
  | add x y hx hy => simp only [map_add, hx, hy]

def serFun (x : Iwasawa (PowerSeries k) G) : PowerSeries (Iwasawa k G) :=
  PowerSeries.mk fun n => Iwasawa.mk (fun U => PowerSeries.coeff n (levSer U (proj U x))) fun U V h => by
    rw [transition_levSer, transition_proj]

theorem map_proj_serFun (U : OpenSubgroup G) (x : Iwasawa (PowerSeries k) G) :
    PowerSeries.map (proj U).toRingHom (serFun x) = levSer U (proj U x) :=
  PowerSeries.ext fun n => by simp [serFun]

theorem ser_ext {x y : PowerSeries (Iwasawa k G)}
    (h : ∀ U : OpenSubgroup G, PowerSeries.map (proj U).toRingHom x = PowerSeries.map (proj U).toRingHom y) : x = y :=
  PowerSeries.ext fun n => Iwasawa.ext fun U => by simpa using congrArg (PowerSeries.coeff n) (h U)

def ser : Iwasawa (PowerSeries k) G →+* PowerSeries (Iwasawa k G) where
  toFun := serFun
  map_one' := ser_ext fun U => by simp only [map_proj_serFun, map_one, map_mul, map_zero, map_add]
  map_mul' x y := ser_ext fun U => by simp only [map_proj_serFun, map_one, map_mul, map_zero, map_add]
  map_zero' := ser_ext fun U => by simp only [map_proj_serFun, map_one, map_mul, map_zero, map_add]
  map_add' x y := ser_ext fun U => by simp only [map_proj_serFun, map_one, map_mul, map_zero, map_add]

theorem proj_coeff_ser (U : OpenSubgroup G) (x : Iwasawa (PowerSeries k) G) (n : ℕ) :
    proj U (PowerSeries.coeff n (ser x)) = PowerSeries.coeff n (levSer U (proj U x)) := by
  simp [ser, serFun]

theorem ser_mapCoeff_C (y : Iwasawa k G) : ser (mapCoeff G PowerSeries.C y) = PowerSeries.C y :=
  PowerSeries.ext fun n => Iwasawa.ext fun U => by
    classical
    rw [proj_coeff_ser]
    refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
    rw [coeff_coeff_levSer, coeff_proj_mapCoeff, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split <;> simp

end

theorem exists_functional {k A X : Type} [Field k] [CommRing A] [Finite X] [CommGroup X] (c : k →+* A)
    (W : Ideal (MonoidAlgebra k X)) {y : MonoidAlgebra A X} (hy : y ∉ W.map (MonoidAlgebra.mapRingHom X c)) :
    ∃ φ : MonoidAlgebra k X →ₗ[k] k, (∀ w ∈ W, φ w = 0) ∧
      (y.coeff.sum fun g a => a * c (φ (MonoidAlgebra.single g 1))) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply hy
  let Wk : Submodule k (MonoidAlgebra k X) := W.restrictScalars k
  let b := Module.Basis.ofVectorSpace k (MonoidAlgebra k X ⧸ Wk)
  choose s hs using fun j => Submodule.Quotient.mk_surjective Wk (b j)
  let M := MonoidAlgebra.mapRingHom X c
  let L : (MonoidAlgebra k X ⧸ Wk) →ₗ[k] MonoidAlgebra k X := b.constr k s
  have hL : ∀ z, z - L (Submodule.Quotient.mk z) ∈ W := fun z => by
    have : Wk.mkQ.comp L = LinearMap.id := b.ext fun j => by simp [L, hs]
    exact (Submodule.Quotient.eq Wk).1 (LinearMap.congr_fun this (Submodule.Quotient.mk z)).symm
  have hsum : y = y.coeff.sum fun g a => algebraMap A _ a * M (MonoidAlgebra.single g 1) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single y]
    refine Finsupp.sum_congr fun g _ => ?_
    simp [M]
  have hMsmul : ∀ (r : k) z, M (r • z) = algebraMap A _ (c r) * M z := fun r z => by
    rw [Algebra.smul_def, map_mul]; simp [M]
  have key : ∀ g, M (MonoidAlgebra.single g 1) = M (MonoidAlgebra.single g 1 - L (Submodule.Quotient.mk (MonoidAlgebra.single g 1)))
      + ∑ j, algebraMap A _ (c (b.repr (Submodule.Quotient.mk (MonoidAlgebra.single g 1)) j)) * M (s j) := fun g => by
    simp only [← hMsmul, ← map_sum, ← map_add]
    congr 1
    rw [show L (Submodule.Quotient.mk (MonoidAlgebra.single g 1)) =
      ∑ j, b.repr (Submodule.Quotient.mk (MonoidAlgebra.single g 1)) j • s j by simp [L, Module.Basis.constr_apply_fintype]]
    abel
  rw [hsum, Finsupp.sum]
  simp_rw [key, mul_add, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  refine add_mem (Ideal.sum_mem _ fun g _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hL _))) ?_
  simp_rw [← Finset.sum_mul, ← map_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  have h0 := h ((b.coord j).comp Wk.mkQ) fun w hw => by
    simp [(Submodule.Quotient.mk_eq_zero Wk).2 hw]
  rw [show (∑ g ∈ y.coeff.support, y.coeff g * c (b.repr (Submodule.Quotient.mk (MonoidAlgebra.single g 1)) j)) = 0 from h0,
    map_zero, zero_mul]
  exact zero_mem _

theorem exists_level {p : ℕ} {A G : Type} [CommRing A] [IsCNL A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    [PComplete p A] (I : Ideal (Iwasawa A G)) {f : Iwasawa A G} (hf : f ∉ I) :
    ∃ U : OpenSubgroup G, proj U f ∉ I.map (proj U).toRingHom := by
  by_contra h
  push Not at h
  refine hf ?_
  have hp : (p : A) ∈ maximalIdeal A := PComplete.mem_maximalIdeal p A
  refine mem_of_mem_sup_pow fun n => ?_
  obtain ⟨U, hU⟩ := adicCont_univChar G (maximalIdeal A) hp n
  obtain ⟨z, hz, e⟩ := (Ideal.mem_map_iff_of_surjective _ (proj_surjective U)).1 (h U)
  refine Submodule.mem_sup.2 ⟨z, hz, f - z, ?_, add_sub_cancel _ _⟩
  rw [maximalIdeal_eq]
  refine (augIdeal_le (I := adicIdeal G (maximalIdeal A) ^ n)).2 hU ?_
  rw [← ker_proj, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact e.symm

theorem isPrime_map {p : ℕ} [Fact p.Prime] {k A G : Type} [Field k] [IsAlgClosed k] [CharP k p] [CommRing A]
    [IsDomain A] [IsCNL A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    (c : k →+* A) (hc : Function.Surjective ((residue A).comp c)) (Q : Ideal (Iwasawa k G)) [Q.IsPrime] :
    (Q.map (mapCoeff G c)).IsPrime := by
  classical
  have : CharP A p := charP_of_injective_ringHom c.injective p
  have hQ1 : Q ≤ (adicIdeal G (⊥ : Ideal k)) := fun x hx => by
    rw [mem_adicIdeal, Ideal.mem_bot]
    by_contra h
    exact Ideal.IsPrime.ne_top' (Q.eq_top_of_isUnit_mem hx ((isUnit_iff x).2 (Ne.isUnit h)))
  refine ⟨fun h => ?_, fun {f g} hfg => ?_⟩
  · have hle : Q.map (mapCoeff G c) ≤ RingHom.ker (aug A G) := Ideal.map_le_iff_le_comap.2 fun x hx => by
      have := (mem_adicIdeal _ _).1 (hQ1 hx)
      rw [Ideal.mem_bot] at this
      simp [this]
    exact RingHom.ker_ne_top (aug A G).toRingHom (top_le_iff.1 (h ▸ hle))
  by_contra hc'
  rw [not_or] at hc'
  have hmap : ∀ U : OpenSubgroup G, (Q.map (mapCoeff G c)).map (proj U).toRingHom =
      (Q.map (proj U).toRingHom).map (MonoidAlgebra.mapRingHom _ c) := fun U => by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
  obtain ⟨U, hU⟩ := exists_level (p := p) _ hc'.1
  obtain ⟨U', hU'⟩ := exists_level (p := p) _ hc'.2
  rw [hmap] at hU hU'
  obtain ⟨φ, hφ, ha⟩ := exists_functional c _ hU
  obtain ⟨φ', hφ', hb⟩ := exists_functional c _ hU'
  obtain ⟨α, hα, hαc⟩ := exists_arc (p := p) c hc (mul_ne_zero ha hb)
  let θ : Iwasawa A G →+* PowerSeries (Iwasawa k G ⧸ Q) :=
    ((PowerSeries.map (Ideal.Quotient.mk Q)).comp ser).comp (mapCoeff G α)
  have hker : Q.map (mapCoeff G c) ≤ RingHom.ker θ := Ideal.map_le_iff_le_comap.2 fun x hx => by
    simp [θ, mapCoeff_mapCoeff, hαc, ser_mapCoeff_C, Ideal.Quotient.eq_zero_iff_mem.2 hx]
  have key : ∀ (V : OpenSubgroup G) (ψ : Level k V →ₗ[k] k) (_ : ∀ w ∈ Q.map (proj V).toRingHom, ψ w = 0)
      (x : Iwasawa A G), θ x = 0 →
      α ((proj V x).coeff.sum fun g a => a * c (ψ (MonoidAlgebra.single g 1))) = 0 := fun V ψ hψ x hx => by
    have := Fintype.ofFinite (G ⧸ V.toSubgroup)
    rw [Finsupp.sum_fintype _ _ (by simp), map_sum]
    refine PowerSeries.ext fun n => ?_
    have h1 : PowerSeries.coeff n (ser (mapCoeff G α x)) ∈ Q :=
      Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [θ] using congrArg (PowerSeries.coeff n) hx)
    have h2 := hψ _ (Ideal.mem_map_of_mem (proj V).toRingHom h1)
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, proj_coeff_ser] at h2
    rw [map_zero, ← h2]
    generalize hz : PowerSeries.coeff n (levSer V (proj V (mapCoeff G α x))) = z
    conv_rhs => rw [← MonoidAlgebra.sum_coeff_single z, Finsupp.sum_fintype _ _ (by simp), map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [show MonoidAlgebra.single g (z.coeff g) = z.coeff g • MonoidAlgebra.single g (1 : k) by simp, map_smul, smul_eq_mul,
      map_mul, show α (c (ψ _)) = _ from RingHom.congr_fun hαc _, PowerSeries.coeff_mul_C, ← hz, coeff_coeff_levSer,
      coeff_proj_mapCoeff]
  have h0 : θ f * θ g = 0 := by rw [← map_mul]; exact hker hfg
  rcases mul_eq_zero.1 h0 with h | h
  · exact hα (by rw [map_mul, key U φ hφ f h, zero_mul])
  · exact hα (by rw [map_mul, key U' φ' hφ' g h, mul_zero])

end ArtinAllFieldsProofs.CompleteLocalDomainArc
