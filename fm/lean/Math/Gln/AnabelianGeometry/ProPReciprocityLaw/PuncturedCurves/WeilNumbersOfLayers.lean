import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Schemes
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.PuncturedCurves.CurvesOfGivenType
import Gln.AnabelianGeometry.CoveringTowers.Forms.Layers.Quotient

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Punctured
open Filter Topology Function AnabelianReciprocityLaw Tower.Forms.Layers
open Descent (isPGroup_quotient_iff)
open scoped Pointwise

variable {p : ℕ} {K : Type} [Field K] {X₀ X : Extension K}

theorem mem_proPResidual_of_eq_one (q : Cusps.ProPQuotient p X₀ X) {e : X₀.E} (one : q.hom e = 1) :
    e ∈ proPResidual p X₀.Δ := by
  have mem : e ∈ X₀.Δ := by rw [MonoidHom.mem_ker, ← q.proj_apply, one, map_one]
  refine mem_of_forall_openNormal isClosed_proPResidual fun N le =>
    (q.eq_one_iff ⟨e, mem⟩).1 one (Cusps.geometricPart N) ((isPGroup_quotient_iff _).2 fun x => ?_)
  obtain ⟨t, ht⟩ : ∃ t, MapClusterPt t atTop fun n : ℕ => x.1 ^ p ^ n := exists_clusterPt_of_compactSpace _
  exact (ht.frequently (p := (· ∈ N)) (N.isOpen.mem_nhds (le (mem_proPResidual x.2 ht)))).exists

theorem conj_mem_of_model [CharZero K] (M : X₀.Model K) (e : X₀.E) : ∀ x ∈ X₀.cuspidal, e * x * e⁻¹ ∈ X₀.cuspidal := by
  obtain ⟨s, rfl⟩ : ∃ s, M.f s = e := by
    obtain ⟨s, hs⟩ := M.C.exists_lift ⟨M.θ, M.θ_algebraMap⟩ (X₀.proj e)
    have : X₀.proj e = X₀.proj (M.f s) := AlgEquiv.ext fun y => M.θ.injective ((hs y).trans (M.proj_apply s y).symm)
    obtain ⟨t, -, ht⟩ := M.map.ge (X₀.proj.eq_iff.1 this)
    exact ⟨s * t, by rw [map_mul, ht, mul_inv_cancel_left]⟩
  rintro x ⟨I, hI, hx⟩
  obtain ⟨V, hV, cusp, hI⟩ := M.cuspGroups.subset hI
  obtain ⟨t, ht, rfl⟩ := hI.subset hx
  exact ⟨(M.C.inertiaGroup (s • V)).map M.f,
    M.cuspGroups.superset ⟨s • V, M.C.smul_mem_places hV s, by rwa [M.C.comap_smul], rfl⟩, s * t * s⁻¹,
    (M.C.mem_inertia_smul _ _).2 (by simpa [mul_assoc] using ht), by rw [map_mul, map_mul, map_inv]⟩

variable [Fact p.Prime]

theorem hasWeilLayers_of_quotient (q : Cusps.ProPQuotient p X₀ X) (weil : HasWeilLayers p X₀) : HasWeilLayers p X := by
  intro Z V
  let R := Z.R.comap q.hom q.continuous
  let r : R →ₜ* Z.R := ⟨.mk' (fun x => ⟨q.hom x, x.2⟩) fun _ _ => Subtype.ext (q.hom.map_mul _ _),
    (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hr : Surjective r := fun ⟨z, hz⟩ => by
    obtain ⟨y, rfl⟩ := q.surjective z
    exact ⟨⟨y, hz⟩, rfl⟩
  let Z' : X₀.Level := ⟨R, Z.L, Z.τ, Z.proj.comp r.toMonoidHom, Z.surjective.comp hr,
    fun y x => (Z.proj_apply (r y) x).trans (DFunLike.congr_fun (q.proj_apply y) _)⟩
  obtain ⟨d, hd, hdr⟩ := exists_kernel_surjection (π := Z'.proj) (π' := Z.proj) r hr fun _ => rfl
  have value (x) : (d x).1.1 = q.hom x.1.1 := congrArg Subtype.val (hdr x)
  have : CompactSpace Z'.proj.ker := Z'.toExtension.compactSpace_Δ
  let T : Z.H1 p →ₗ[ℚ_[p]] Z'.H1 p := (LinearMap.funLeft _ _ d).restrict fun u hu =>
    ⟨hu.1.comp d.continuous, fun x y => by simp only [LinearMap.funLeft_apply, map_mul, hu.2.1],
      fun x hx => hu.2.2 (d x) (q.cuspidal_eq.superset ⟨_, hx, (value x).symm⟩)⟩
  have hT : Bijective T := by
    refine ⟨fun u v e => Subtype.ext (hd.injective_comp_right (congrArg Subtype.val e)), fun u => ?_⟩
    have h₀ (x) (hx : d x = 1) : u.1 x = 0 := by
      refine eq_zero_of_mem_proPResidual (P := X₀.Δ)
        ⟨.mk' (fun x : Z'.proj.ker => x.1.1) fun _ _ => rfl, continuous_subtype_val.comp continuous_subtype_val⟩
        (Subtype.val_injective.comp Subtype.val_injective) (fun y hy => ?_) u.2.1 u.2.2.1
        (mem_proPResidual_of_eq_one q ((value x).symm.trans (congrArg (·.1.1) hx)))
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one Z.R.isOpen Z.R.one_mem
      obtain ⟨n, hn⟩ := (isPGroup_quotient_iff _).1 (q.isProPGroup (Cusps.geometricPart N)) (q.geometricHom ⟨y, hy⟩)
      have mem : q.hom (y ^ p ^ n) ∈ Z.R := by rw [map_pow]; exact hN hn
      exact ⟨n, ⟨⟨_, mem⟩, (Z'.mem_ker_proj _).2 (pow_mem hy _)⟩, rfl⟩
    have hu (x) : u.1 (surjInv hd (d x)) = u.1 x := by
      have := u.2.2.1 x (x⁻¹ * surjInv hd (d x))
      rwa [mul_inv_cancel_left, h₀ (x⁻¹ * _) (by simp [surjInv_eq hd]), add_zero] at this
    refine ⟨⟨fun z => u.1 (surjInv hd z), ?_, hd.forall₂.2 fun x y => ?_, ?_⟩, Subtype.ext (funext hu)⟩
    · exact (IsQuotientMap.of_surjective_continuous hd d.continuous).continuous_iff.2 (u.2.1.congr fun x => (hu x).symm)
    · simp only [← map_mul, hu, u.2.2.1]
    · rintro ⟨⟨z, hz⟩, ker⟩ cuspidal
      obtain ⟨y, hy, (rfl : q.hom y = z)⟩ := q.cuspidal_eq.subset cuspidal
      let x : Z'.proj.ker := ⟨⟨y, hz⟩, ker⟩
      exact (congrArg (fun z => u.1 (surjInv hd z)) (Subtype.ext (hdr x).symm)).trans ((hu x).trans (u.2.2.2 x hy))
  refine weil Z' ⟨V.N, V.basis.map (.ofBijective T hT), V.ρ, fun y x => ?_⟩
  have : d (MulAut.conjNormal y x) = MulAut.conjNormal (r y) (d x) := Subtype.ext <| by
    rw [hdr, MulAut.conjNormal_apply, MulAut.conjNormal_apply, hdr, map_mul, map_mul, map_inv]
  have key := V.conj (r y) (d x)
  rw [← this] at key
  exact key

theorem hasWeilLayers_of_isPuncturedCurve [NumberField K] (law : ReciprocityLaw) (hX : IsProHyperbolic p X)
    (h : IsPuncturedCurve p X) : HasWeilLayers p X := by
  obtain ⟨M⟩ := Cusps.isPuncturedCurve_iff.1 h
  obtain ⟨X₀, q, M₀, -⟩ := M.exists_proPQuotient
  obtain ⟨x, y, ne⟩ := q.geometricHom_surjective.exists₂.1 (exists_mul_ne hX)
  have r := law K X₀ ⟨typeOfModel K K X₀ M₀ ⟨x, y, fun e => ne (by rw [← map_mul, e, map_mul])⟩, conj_mem_of_model M₀⟩
  have curve : X₀.IsCurve := (AnabelianReciprocityLaw.curveIffCurveOver K X₀).2 ((AnabelianReciprocityLaw.curveOverIffModel K K X₀).2 ⟨M₀⟩)
  have weil : X₀.HasWeilLayers := (r.equivalent _ (by simp) _ (by simp)).1 curve
  exact hasWeilLayers_of_quotient q (weil p)

end MainClauses.AnabelianReciprocity.ProP.Punctured
