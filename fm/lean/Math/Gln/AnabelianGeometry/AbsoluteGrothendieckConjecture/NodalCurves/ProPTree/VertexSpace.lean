import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.CosetSpaces

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def cosetRightMul (H K : Subgroup F) (g : F) (h : ∀ c ∈ H, g⁻¹ * c * g ∈ K) : F ⧸ H → F ⧸ K :=
  Quotient.map' (fun x => x * g) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have := h _ hab
    convert this using 1
    group

theorem cosetRightMul_mk (H K : Subgroup F) (g : F) (h : ∀ c ∈ H, g⁻¹ * c * g ∈ K) (x : F) :
    cosetRightMul H K g h (x : F ⧸ H) = ((x * g : F) : F ⧸ K) := rfl

theorem continuous_cosetRightMul (H K : Subgroup F) (g : F) (h : ∀ c ∈ H, g⁻¹ * c * g ∈ K) :
    Continuous (cosetRightMul H K g h) :=
  Continuous.quotient_map' (continuous_mul_const g) _

theorem cosetRightMul_smul (H K : Subgroup F) (g : F) (h : ∀ c ∈ H, g⁻¹ * c * g ∈ K) (a : F) (y : F ⧸ H) :
    cosetRightMul H K g h (a • y) = a • cosetRightMul H K g h y := by
  induction y using QuotientGroup.induction_on with | _ x => ?_
  show ((a * x * g : F) : F ⧸ K) = ((a * (x * g) : F) : F ⧸ K)
  rw [mul_assoc]

theorem pt_mk_lc (N : Subgroup F) (hN : IsOpen (N : Set F)) : IsLocallyConstant (fun x : F => (x : F ⧸ N)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h1 : IsOpen {y : F | x⁻¹ * y ∈ N} := hN.preimage (continuous_const.mul continuous_id)
  filter_upwards [h1.mem_nhds (show x⁻¹ * x ∈ N by rw [inv_mul_cancel]; exact N.one_mem)] with y hy
  exact (QuotientGroup.eq.2 hy).symm

theorem pt_lc_sig {ι Y : Type} (H : ι → Subgroup F) (g : (Σ i, F ⧸ H i) → Y)
    (hg : ∀ i, IsLocallyConstant fun x : F => g ⟨i, (x : F ⧸ H i)⟩) : IsLocallyConstant g := by
  intro s
  rw [isOpen_sigma_iff]
  intro i
  rw [← (QuotientGroup.isQuotientMap_mk (H i)).isOpen_preimage]
  exact hg i s

variable {m k : ℕ} (D : Fin m → Subgroup F) (vo vt : Fin k → Fin m) (yt t : Fin k → F)

abbrev pt_V : Type := Σ v : Fin m, F ⧸ D v

def pt_o (ho : ∀ e, ∀ c ∈ Cyc (yt e), (t e)⁻¹ * c * t e ∈ D (vo e)) : procyclicCosetSpace yt → pt_V D :=
  fun z => ⟨vo z.1, cosetRightMul _ _ (t z.1) (ho z.1) z.2⟩

theorem pt_one_mem (ht : ∀ e, Cyc (yt e) ≤ D (vt e)) (e : Fin k) :
    ∀ c ∈ Cyc (yt e), (1 : F)⁻¹ * c * 1 ∈ D (vt e) := fun c hc => by simpa using ht e hc

def pt_t (ht : ∀ e, Cyc (yt e) ≤ D (vt e)) : procyclicCosetSpace yt → pt_V D :=
  fun z => ⟨vt z.1, cosetRightMul _ _ 1 (pt_one_mem D vt yt ht z.1) z.2⟩

variable {D vo vt yt t}

theorem pt_o_mk (ho : ∀ e, ∀ c ∈ Cyc (yt e), (t e)⁻¹ * c * t e ∈ D (vo e)) (e : Fin k) (x : F) :
    pt_o D vo yt t ho ⟨e, (x : F ⧸ Cyc (yt e))⟩ = ⟨vo e, ((x * t e : F) : F ⧸ D (vo e))⟩ := rfl

theorem pt_t_mk (ht : ∀ e, Cyc (yt e) ≤ D (vt e)) (e : Fin k) (x : F) :
    pt_t D vt yt ht ⟨e, (x : F ⧸ Cyc (yt e))⟩ = ⟨vt e, ((x : F) : F ⧸ D (vt e))⟩ := by
  show (⟨vt e, ((x * 1 : F) : F ⧸ D (vt e))⟩ : pt_V D) = _
  rw [mul_one]

theorem pt_o_cont (ho : ∀ e, ∀ c ∈ Cyc (yt e), (t e)⁻¹ * c * t e ∈ D (vo e)) :
    Continuous (pt_o D vo yt t ho) :=
  continuous_sigma fun e => by
    show Continuous fun y => (⟨vo e, cosetRightMul _ _ (t e) (ho e) y⟩ : pt_V D)
    exact continuous_sigmaMk.comp (continuous_cosetRightMul _ _ _ _)

theorem pt_t_cont (ht : ∀ e, Cyc (yt e) ≤ D (vt e)) : Continuous (pt_t D vt yt ht) :=
  continuous_sigma fun e => by
    show Continuous fun y => (⟨vt e, cosetRightMul _ _ 1 (pt_one_mem D vt yt ht e) y⟩ : pt_V D)
    exact continuous_sigmaMk.comp (continuous_cosetRightMul _ _ _ _)

theorem pt_o_smul (ho : ∀ e, ∀ c ∈ Cyc (yt e), (t e)⁻¹ * c * t e ∈ D (vo e)) (g : F) (z : procyclicCosetSpace yt) :
    pt_o D vo yt t ho (g • z) = g • pt_o D vo yt t ho z := by
  obtain ⟨e, y⟩ := z
  show (⟨vo e, cosetRightMul _ _ (t e) (ho e) (g • y)⟩ : pt_V D) = ⟨vo e, g • cosetRightMul _ _ (t e) (ho e) y⟩
  rw [cosetRightMul_smul]

theorem pt_t_smul (ht : ∀ e, Cyc (yt e) ≤ D (vt e)) (g : F) (z : procyclicCosetSpace yt) :
    pt_t D vt yt ht (g • z) = g • pt_t D vt yt ht z := by
  obtain ⟨e, y⟩ := z
  show (⟨vt e, cosetRightMul _ _ 1 (pt_one_mem D vt yt ht e) (g • y)⟩ : pt_V D) =
    ⟨vt e, g • cosetRightMul _ _ 1 (pt_one_mem D vt yt ht e) y⟩
  rw [cosetRightMul_smul]

theorem pt_smul_one (v : Fin m) (g : F) :
    g • (⟨v, ((1 : F) : F ⧸ D v)⟩ : pt_V D) = ⟨v, ((g : F) : F ⧸ D v)⟩ := by
  show (⟨v, ((g * 1 : F) : F ⧸ D v)⟩ : pt_V D) = _
  rw [mul_one]

theorem pt_stab (v : Fin m) : stabilizer F (⟨v, ((1 : F) : F ⧸ D v)⟩ : pt_V D) = D v := by
  ext g
  rw [mem_stabilizer_iff, pt_smul_one]
  constructor
  · intro h
    have h2 := sigma_mk_injective h
    rw [QuotientGroup.eq] at h2
    simpa using inv_mem h2
  · intro h
    have h2 : ((g : F) : F ⧸ D v) = ((1 : F) : F ⧸ D v) :=
      QuotientGroup.eq.2 (by rw [mul_one]; exact inv_mem h)
    rw [h2]

end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
