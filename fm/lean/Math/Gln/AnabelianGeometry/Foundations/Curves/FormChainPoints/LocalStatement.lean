import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PointsFromFamily
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.LocalEquations

noncomputable section

open Classical

namespace PadicSections.G.LocalStatement

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.RationalPointsOfForm PadicSections.G.FrobeniusPowerFamilies

theorem loc_of (hAv : LocalEquationExistence₂) (hRd : LocalEquationAuxiliaryD) (hPv : PlaceDivisorSecondStatement) (hGn : PlaceDivisorTowerClause) : Loc := by
  intro p k Ω _ _ _ hp hU C hC hg L hL hA F hF hFm
  refine ⟨C.g, ?_⟩
  intro i j h v E hv hE0 hEg hGl V hVE
  have : Fact p.Prime := ⟨hp⟩
  have hk : CharP k p := hU.1
  have : IsSepClosed L := hL.1
  haveI hΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  haveI : ExpChar Ω p := ExpChar.prime hp
  have hUm := PadicSections.G.InfiniteUnionOfPoints.um_powerSubfield hp hU L hL j
  have hMd := hv.1
  have hsep1 : IsSepClosed (PowerSubfieldExtension (Ω := Ω) p L (i + C.g) j h) := by
    have : IsSepClosed (Lpw p (i + C.g) L) := PadicSections.G.FrobeniusPowerSepClosed.isSepClosed_powerSubfield hp L _
    let φ : Lpw p (i + C.g) L →+* PowerSubfieldExtension (Ω := Ω) p L (i + C.g) j h :=
      { toFun := fun x => ⟨algebraMap k Ω x, ⟨x, x.2, rfl⟩⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp }
    have hsurj : Function.Surjective φ := by
      rintro ⟨_, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    exact PadicSections.G.FrobeniusPowerSepClosed.sepClosed_of_equiv (RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩)
  obtain ⟨γ, hγ⟩ := hAv p (Lpw p j L) k Ω hp hUm (Cv.dn (Lpw p j L) C (F j) v) hMd _ E hGl
  obtain ⟨t, -, -, ht⟩ := (hGn p (Lpw p j L) k Ω hp hUm (Cv.dn (Lpw p j L) C (F j) v) hMd).1 V
  have h0 : 0 ≤ E V := by simpa using Finsupp.le_def.1 hE0 V
  have hne : E V ≠ 0 := Finsupp.mem_support_iff.1 hVE
  have hm : ((E V).toNat : ℤ) = E V := Int.toNat_of_nonneg h0
  have hval : V.1.valuation (γ V) = V.1.valuation (t - algebraMap Ω (Cv.dn (Lpw p j L) C (F j) v).F
      ((Cv.dn (Lpw p j L) C (F j) v).vl V t)) ^ (E V).toNat := by
    rw [← zpow_natCast, hm]
    exact (hγ V).2 _ ht
  have h1m : 1 ≤ (E V).toNat := by omega
  have hmg : (E V).toNat ≤ p ^ C.g := by
    have h2 := hEg V
    have h3 : C.g < p ^ C.g := Nat.lt_pow_self hp.one_lt
    omega
  have hres := hRd p (Lpw p j L) k Ω hp hUm (Cv.dn (Lpw p j L) C (F j) v) hMd _ V _ (γ V) _ C.g hsep1
    (hγ V).1 ht hval h1m hmg
  refine (hPv p (Lpw p j L) k Ω hp hUm (Cv.dn (Lpw p j L) C (F j) v) hMd _ V).2 ?_
  intro f hf hfV
  have hfFL : f ∈ (Cv.dn (Lpw p j L) C (F j) v).FunctionSubfieldOver (PowerSubfieldExtension (Ω := Ω) p L (i + C.g) j h) :=
    Subfield.subset_closure (Or.inl hf)
  obtain ⟨a, ha, hae⟩ := (show _ ∈ (Lpw p (i + C.g) L).map (algebraMap k Ω) from hres f hfFL hfV)
  obtain ⟨e, heL, rfl⟩ := PadicSections.G.FrobeniusPowerSeparableRoot.exists_root_of_mem_powerSubfield hp L (i + C.g) ha
  refine ⟨e ^ p ^ i, Subfield.subset_closure ⟨e, heL, rfl⟩, ?_⟩
  apply (iterateFrobenius Ω p C.g).injective
  rw [iterateFrobenius_def, iterateFrobenius_def, ← hae, ← map_pow, ← pow_mul, ← pow_add]

end PadicSections.G.LocalStatement
