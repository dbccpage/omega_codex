import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticeChainComplex.Defs

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.LatticeChainAction₂

open ArtinAllFieldsProofs.Dim

variable {N n ℓ k : ℕ}

theorem latticeAction_one (L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)) :
    matrixImageSubgroup (1 : GL (Fin N) (IntLocalizationAway n ℓ k)) L = L := by
  ext v
  simp [matrixImageSubgroup]

theorem subgroupAction_mul (g h : GL (Fin N) (IntLocalizationAway n ℓ k)) (L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)) :
    matrixImageSubgroup (g * h) L = matrixImageSubgroup g (matrixImageSubgroup h L) := by
  unfold matrixImageSubgroup
  rw [AddSubgroup.map_map]
  congr 1
  apply DFunLike.ext
  intro v
  show ((g * h : GL (Fin N) (IntLocalizationAway n ℓ k)) : Matrix (Fin N) (Fin N) (IntLocalizationAway n ℓ k)).mulVec v =
    (g : Matrix (Fin N) (Fin N) (IntLocalizationAway n ℓ k)).mulVec
      ((h : Matrix (Fin N) (Fin N) (IntLocalizationAway n ℓ k)).mulVec v)
  rw [Matrix.mulVec_mulVec, Units.val_mul]

theorem latticeAction_mono (g : GL (Fin N) (IntLocalizationAway n ℓ k)) {L L' : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)}
    (h : L ≤ L') : matrixImageSubgroup g L ≤ matrixImageSubgroup g L' :=
  AddSubgroup.map_mono h

theorem latticeAction_injective (g : GL (Fin N) (IntLocalizationAway n ℓ k)) :
    Function.Injective (matrixImageSubgroup (N := N) (n := n) (ℓ := ℓ) (k := k) g) := by
  intro L L' h
  have h' := congrArg (matrixImageSubgroup g⁻¹) h
  rwa [← subgroupAction_mul, ← subgroupAction_mul, inv_mul_cancel, latticeAction_one, latticeAction_one] at h'

variable (hI : ∀ (g : GL (Fin N) (IntLocalizationAway n ℓ k)) (L : AddSubgroup (Fin N → IntLocalizationAway n ℓ k)),
  IsLat N n ℓ k L → IsLat N n ℓ k (matrixImageSubgroup g L))

def actV (g : GL (Fin N) (IntLocalizationAway n ℓ k)) (L : LatticeVertex N n ℓ k) : LatticeVertex N n ℓ k :=
  ⟨matrixImageSubgroup g L.1, hI g L.1 L.2⟩

theorem vertexAction_strictMono (g : GL (Fin N) (IntLocalizationAway n ℓ k)) : StrictMono (actV hI g) := by
  intro L L' h
  refine lt_of_le_of_ne (latticeAction_mono g h.le) ?_
  intro e
  exact h.ne (Subtype.ext (latticeAction_injective g (congrArg Subtype.val e)))

theorem vertexAction_rel (g : GL (Fin N) (IntLocalizationAway n ℓ k)) {L L' : LatticeVertex N n ℓ k}
    (h : (latAdm N n ℓ k).rel L L') : (latAdm N n ℓ k).rel (actV hI g L) (actV hI g L') := by
  rintro v ⟨w, hw, rfl⟩
  refine ⟨(ℓ : IntLocalizationAway n ℓ k) • w, h w hw, ?_⟩
  exact map_smul (Matrix.mulVecLin (g : Matrix (Fin N) (Fin N) (IntLocalizationAway n ℓ k))) _ w

def latticeChainAction (i : ℕ) (g : GL (Fin N) (IntLocalizationAway n ℓ k)) (c : OrderedSimplex (latAdm N n ℓ k) i) :
    OrderedSimplex (latAdm N n ℓ k) i :=
  ⟨actV hI g ∘ c.1, (vertexAction_strictMono hI g).comp c.2.1, vertexAction_rel hI g c.2.2⟩

theorem latticeChainAction_one (i : ℕ) (c : OrderedSimplex (latAdm N n ℓ k) i) : latticeChainAction hI i 1 c = c :=
  Subtype.ext (funext fun j => Subtype.ext (latticeAction_one (c.1 j).1))

theorem latticeChainAction_mul (i : ℕ) (g h : GL (Fin N) (IntLocalizationAway n ℓ k)) (c : OrderedSimplex (latAdm N n ℓ k) i) :
    latticeChainAction hI i (g * h) c = latticeChainAction hI i g (latticeChainAction hI i h c) :=
  Subtype.ext (funext fun j => Subtype.ext (subgroupAction_mul g h (c.1 j).1))

def latticeChainPerm (i : ℕ) : GL (Fin N) (IntLocalizationAway n ℓ k) →* Equiv.Perm (OrderedSimplex (latAdm N n ℓ k) i) where
  toFun g :=
    { toFun := latticeChainAction hI i g
      invFun := latticeChainAction hI i g⁻¹
      left_inv := fun c => by rw [← latticeChainAction_mul, inv_mul_cancel, latticeChainAction_one]
      right_inv := fun c => by rw [← latticeChainAction_mul, mul_inv_cancel, latticeChainAction_one] }
  map_one' := Equiv.ext (latticeChainAction_one hI i)
  map_mul' g h := Equiv.ext (latticeChainAction_mul hI i g h)

theorem bd_equiv (i : ℕ) (g : GL (Fin N) (IntLocalizationAway n ℓ k))
    (z : OrderedSimplex (latAdm N n ℓ k) (i + 1) →₀ ℤ) :
    bd (latAdm N n ℓ k) i (Finsupp.mapDomain (latticeChainPerm hI (i + 1) g) z) =
      Finsupp.mapDomain (latticeChainPerm hI i g) (bd (latAdm N n ℓ k) i z) := by
  have key : (bd (latAdm N n ℓ k) i).comp (Finsupp.lmapDomain ℤ ℤ (latticeChainPerm hI (i + 1) g)) =
      (Finsupp.lmapDomain ℤ ℤ (latticeChainPerm hI i g)).comp (bd (latAdm N n ℓ k) i) := by
    apply Finsupp.lhom_ext
    intro c m
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, bd,
      Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    rfl
  exact LinearMap.congr_fun key z

theorem aug_equiv (g : GL (Fin N) (IntLocalizationAway n ℓ k)) (z : OrderedSimplex (latAdm N n ℓ k) 0 →₀ ℤ) :
    aug (latAdm N n ℓ k) (Finsupp.mapDomain (latticeChainPerm hI 0 g) z) = aug (latAdm N n ℓ k) z := by
  simp [aug, Finsupp.linearCombination_mapDomain, Function.comp_def]

end ArtinAllFieldsLemmas.LatticeChainAction₂

open ArtinAllFieldsLemmas.LatticeChainAction₂ in
theorem ArtinAllFieldsProofs.Dim.latJoin_holds : ArtinAllFieldsProofs.Dim.LatJoin := by
  unfold ArtinAllFieldsProofs.Dim.LatJoin ArtinAllFieldsProofs.Dim.Lattice
  intro hDD hI hS hF hC hA N n ℓ k hn hl hd hk
  obtain ⟨dd, da⟩ := hDD (LatticeVertex N n ℓ k) (latAdm N n ℓ k)
  obtain ⟨ex, ex0⟩ := hA N n ℓ k hn hl hd hk
  have hI' := hI N n ℓ k hn hl hd hk
  refine ⟨fun i => OrderedSimplex (latAdm N n ℓ k) i, latticeChainPerm hI', ?_, ?_, bd (latAdm N n ℓ k),
    aug (latAdm N n ℓ k), bd_equiv hI', aug_equiv hI', ?_, ?_, ?_⟩
  · intro i c
    refine hS N n ℓ k hn hl hd hk (c.1 0).1 (c.1 0).2 _ ?_
    intro g hg
    exact congrArg Subtype.val (congrFun (congrArg Subtype.val (show latticeChainPerm hI' i g c = c from hg)) 0)
  · intro i hi
    exact ⟨fun c => absurd (hF N n ℓ k hn hl hd hk i ⟨c⟩) (not_le.2 hi)⟩
  · let L : LatticeVertex N n ℓ k := ⟨L0 N n ℓ k, (hC N n ℓ k hn hl hd hk).1⟩
    have hr : (latAdm N n ℓ k).rel L L := by
      intro v hv
      have e : (ℓ : IntLocalizationAway n ℓ k) • v = ℓ • v := by
        ext j
        simp
      show (ℓ : IntLocalizationAway n ℓ k) • v ∈ L.1
      rw [e]
      exact L.1.nsmul_mem hv ℓ
    let c : OrderedSimplex (latAdm N n ℓ k) 0 :=
      ⟨fun _ => L, fun a b h => absurd h (by simp [Subsingleton.elim (α := Fin 1) a b]), hr⟩
    intro m
    exact ⟨Finsupp.single c m, by simp [aug]⟩
  · exact le_antisymm (LinearMap.range_le_ker_iff.2 da) ex0
  · intro i
    exact le_antisymm (LinearMap.range_le_ker_iff.2 (dd i)) (ex i)
