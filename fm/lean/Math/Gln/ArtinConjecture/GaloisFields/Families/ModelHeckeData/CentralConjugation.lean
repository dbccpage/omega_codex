import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.CentralContinuity
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.FrobeniusHeckeCoefficient
open ArtinSoluble ArtinSoluble.Main Filter Topology
open DworkFamily.St (Gal AbsGaloisRat)
open scoped Pointwise

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p}

theorem mem_GK_iff_toGQ_mem_gal (x : 𝔾 B.p) : x ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D ↔ toAbsoluteGalois B.p x ∈ Gal G.D.K := Iff.rfl

theorem g0_F (M : G.Model Bz) : toAbsoluteGalois B.p M.S.c ∈ Gal G.D.F := (M.fits.F _).1 M.S.c_mem_F
theorem g0_E (M : G.Model Bz) : toAbsoluteGalois B.p M.S.c ∉ Gal B.E := fun h => M.S.c_notMem_E ((M.fits.E _).2 h)
theorem g0_sq (M : G.Model Bz) : toAbsoluteGalois B.p M.S.c ^ 2 ∈ Gal G.D.K := by
  have h : M.S.c * M.S.c ∈ M.S.K := M.S.Kω_le_K (proPKer_le M.S.Kω.isOpen M.S.c_sq)
  have := (M.fits.K _).1 h
  rwa [map_mul, ← sq] at this

theorem conj_gal (M : G.Model Bz) {t y : AbsGaloisRat} (ht : t ∈ Gal G.D.F) (hy : y ∈ Gal G.D.K) :
    t * y * t⁻¹ ∈ Gal G.D.K := by
  have ht' : ofAbsGaloisRat B.p t ∈ M.S.F := (M.fits.F _).2 (by simpa using ht)
  have hy' : ofAbsGaloisRat B.p y ∈ M.S.K := (M.fits.K _).2 (by simpa using hy)
  have := (M.fits.K _).1 (M.S.K_galois.conj_mem _ ht' _ hy')
  simpa using this

theorem conj_mem (M : G.Model Bz) {a x : 𝔾 B.p} (ha : toAbsoluteGalois B.p a ∈ Gal G.D.F) (hx : x ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D) :
    a * x * a⁻¹ ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D := by
  rw [mem_GK_iff_toGQ_mem_gal] at hx ⊢
  simpa using conj_gal M ha hx

theorem under_smul' {F : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {s : AbsGaloisRat} (hs : s ∈ Gal F) :
    (s • P).under (NumberField.RingOfIntegers F) = P.under (NumberField.RingOfIntegers F) := by
  ext x
  simp only [Ideal.under_def, Ideal.mem_comap]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : s⁻¹ • (algebraMap (NumberField.RingOfIntegers F) DworkFamily.St.Zb x) = algebraMap _ DworkFamily.St.Zb x := by
    apply Subtype.ext
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 ((Gal F).inv_mem hs) _ (x : F).2
  rw [this]

theorem lies_smul {F : DworkFamily.St.Fld} {v : QPlace} {s : AbsGaloisRat} (hs : s ∈ Gal F) {u : RamanujanSelberg.Pl F}
    (h : ArtinGalois.Fam.Lies v.ideal u) : ArtinGalois.Fam.Lies (s • v).ideal u :=
  ⟨(s • v).isMaximal, (under_smul' hs).trans h.2⟩

theorem smul_mem_SR (M : G.Model Bz) {h : 𝔾 B.p} (hh : toAbsoluteGalois B.p h ∈ Gal G.D.F) {w : Place B.p}
    (hw : w ∈ ArtinGalois.Fam.FamilyThroughAnchor.SR G.D) : h • w ∈ ArtinGalois.Fam.FamilyThroughAnchor.SR G.D := by
  obtain ⟨g, v, hg, rfl, hv⟩ := hw
  set t := toAbsoluteGalois B.p h
  refine ⟨h * g * (ofAbsGaloisRat B.p t)⁻¹, fun m => t • v m, ?_, ?_, ?_⟩
  · rw [mem_GK_iff_toGQ_mem_gal]; simpa [t] using conj_gal M hh hg
  · rw [mul_smul, mul_smul]
    congr 2
    rw [eq_inv_smul_iff]
    exact Place.ofSeq_smul (p := B.p) (fun _ => t) v
  · rcases hv with ⟨s, hs, hl⟩ | ⟨i, hl⟩
    · exact Or.inl ⟨s, hs, fun n => lies_smul hh (hl n)⟩
    · exact Or.inr ⟨i, hl.mono fun n h => lies_smul hh h⟩


theorem conj_ramKer {p : ℕ} {K : Subgroup (𝔾 p)} {S : Set (Place p)} {h : 𝔾 p}
    (hK : ∀ x ∈ K, h * x * h⁻¹ ∈ K) (hS : ∀ w ∉ S, h • w ∉ S) {y : 𝔾 p} (hy : y ∈ ramKer K S) :
    h * y * h⁻¹ ∈ ramKer K S := by
  have : ramKer K S ≤ (ramKer K S).comap (MulAut.conj h).toMonoidHom := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      (isClosed_closure.preimage (IsTopologicalGroup.continuous_conj h))
    rintro _ ⟨w, hw, a, ha, x, hx, rfl⟩
    have hx' := Subgroup.mem_inf.1 hx
    refine subset_closure (Subgroup.subset_closure ⟨h • w, hS w hw, h * a * h⁻¹, hK a ha, h * x * h⁻¹,
      Subgroup.mem_inf.2 ⟨?_, hK x hx'.2⟩, by simp [mul_assoc]⟩)
    rw [Place.mem_I_smul]; simpa [mul_assoc] using hx'.1
  simpa using this hy

def c0 (M : G.Model Bz) : 𝔾 B.p := ofAbsGaloisRat B.p (toAbsoluteGalois B.p M.S.c)

theorem c0_F (M : G.Model Bz) : toAbsoluteGalois B.p (c0 M) ∈ Gal G.D.F := by simpa [c0] using g0_F M

def κ (M : G.Model Bz) : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D →* ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D where
  toFun x := ⟨c0 M * x * (c0 M)⁻¹, conj_mem M (c0_F M) x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_assoc]

theorem continuous_κ (M : G.Model Bz) : Continuous (κ M) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem gl_one_inv_entry {p : ℕ} [Fact p.Prime] (a : GL (Fin 1) (DworkFamily.St.Ql p)) : (a⁻¹).val 0 0 = (a.val 0 0)⁻¹ := by
  have h := congrArg (fun m : Matrix (Fin 1) (Fin 1) (DworkFamily.St.Ql p) => m 0 0) (Units.mul_inv a)
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h
  exact eq_inv_of_mul_eq_one_right h

theorem polar_inv {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {t s : AbsGaloisRat} {ρ : DworkFamily.St.Rep B.p 1}
    (hp : ArtinGalois.Fam.Polar B t φ) (hc : ArtinGalois.Fam.IsCentralCharacterAvatar B φ ρ) (hK : t * s * t⁻¹ ∈ Gal K) (h2 : t ^ 2 ∈ Gal K)
    (hs : s ∈ Gal K) : (ρ s).val 0 0 = ((ρ (t * s * t⁻¹)).val 0 0)⁻¹ := by
  obtain ⟨φ1, hφ1, -, hb⟩ := id hc
  have hrep := hb.2.1
  have e1 := hp.2 ρ hc 1 (one_mem _)
  have e2 := hp.2 ρ hc s hs
  have hsq : (t * s) ^ 2 = t * s * t⁻¹ * t ^ 2 * s := by
    simp only [sq, mul_assoc, inv_mul_cancel_left]
  rw [hsq, hrep.1 _ (mul_mem hK h2) _ hs, hrep.1 _ hK _ h2] at e2
  rw [mul_one] at e1
  rw [e1, mul_one] at e2
  rw [eq_inv_of_mul_eq_one_right e2, gl_one_inv_entry]

theorem ω_eq (M : G.Model Bz) (a : AbsGaloisRat) : G.A.ω a = (M.S.ω (ofAbsGaloisRat B.p a) : ℤ) := by
  rw [M.fits.ω, toAbsGaloisRat_ofAbsGaloisRat]

theorem isCen' (hF : FamilyTheorems) (M : G.Model Bz) {ζ : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D →* G.fam.TTˣ} (hζ : G.fam.IsCen ζ) :
    G.fam.IsCen ((ζ.comp (κ M))⁻¹) := by
  obtain ⟨h1, h2, h3⟩ := id hζ
  refine ⟨fun k => ?_, fun g hg => ?_, ?_⟩
  · obtain ⟨U, hU⟩ := h1 k
    refine ⟨OpenSubgroup.comap (κ M) (continuous_κ M) U, fun g hg => ?_⟩
    have := hU _ hg
    simp only [MonoidHom.inv_apply, MonoidHom.comp_apply]
    have e : (((ζ (κ M g))⁻¹ : G.fam.TTˣ) : G.fam.TT) - 1 =
        -(((ζ (κ M g))⁻¹ : G.fam.TTˣ) * ((ζ (κ M g) : G.fam.TT) - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one]; ring
    rw [e]; exact neg_mem (Ideal.mul_mem_left _ _ this)
  · simp only [MonoidHom.inv_apply, MonoidHom.comp_apply, inv_eq_one]
    refine h2 _ (conj_ramKer (fun x hx => conj_mem M (c0_F M) hx) (fun w hw h' => hw ?_) hg)
    have := smul_mem_SR M (h := (c0 M)⁻¹) (by rw [map_inv]; exact inv_mem (c0_F M)) h'
    simpa using this
  · intro χ x Fs ρ hA hC s g hs hg
    set t := toAbsoluteGalois B.p M.S.c with ht
    have hcong := (((hF.f10_1 B G.D G.A c G.φ0 G.seed).2 G.𝔊 G.fam.can).2 G.fam).2.2 ζ hζ
    have polarization_condition := hF.f8_2c B G.D c G.𝔊 G.φ0 G.fam t G.A.ω ζ (g0_F M) (g0_E M) (g0_sq M)
      (fun a => by rw [ω_eq M]; rcases Int.units_eq_one_or (M.S.ω (ofAbsGaloisRat B.p a)) with h | h <;> simp [h])
      (fun a _ b _ => by simp only [ω_eq M, map_mul, Units.val_mul]) hζ hcong χ x Fs hA
    have hs' : ∀ n, t * s n * t⁻¹ ∈ Gal G.D.K := fun n => conj_gal M (g0_F M) (hs n)
    have hg' : (κ M g).1 = ofSeq B.p (fun n => t * s n * t⁻¹) := by
      rw [show (fun n => t * s n * t⁻¹) = (fun _ => t) * s * (fun _ => t)⁻¹ from rfl, map_mul, map_mul,
        map_inv, ← hg]
      rfl
    have hT := h3 χ x Fs ρ hA hC (fun n => t * s n * t⁻¹) (κ M g) hs' hg'
    have hev : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ((ρ n (t * s n * t⁻¹)).val 0 0)⁻¹ = (ρ n (s n)).val 0 0 := by
      filter_upwards [polarization_condition, hC] with n hp hc
      exact (polar_inv hp.1 hc (hs' n) (g0_sq M) (hs n)).symm
    have hne : x (ζ (κ M g) : G.fam.TT) ≠ 0 := ((ζ (κ M g)).isUnit.map x).ne_zero
    simp only [MonoidHom.inv_apply, MonoidHom.comp_apply, map_units_inv]
    exact (hT.inv₀ hne).congr' hev

theorem anti (hF : FamilyTheorems) (M : G.Model Bz) {ζ : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D →* G.fam.TTˣ} (hζ : G.fam.IsCen ζ)
    (x : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D) (hx : M.S.c * x.1 * M.S.c⁻¹ ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D) :
    ζ ⟨M.S.c * x.1 * M.S.c⁻¹, hx⟩ = (ζ x)⁻¹ := by
  have huniq : (ζ.comp (κ M))⁻¹ = ζ := (hF.f8_2b B G.D c G.𝔊 G.φ0 G.fam).1.unique (isCen' hF M hζ) hζ
  have hk : ∀ y, ζ (κ M y) = (ζ y)⁻¹ := fun y => by
    have := DFunLike.congr_fun huniq y
    simp only [MonoidHom.inv_apply, MonoidHom.comp_apply] at this
    rw [← this, inv_inv]
  have hu : (c0 M)⁻¹ * M.S.c ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D := by
    rw [mem_GK_iff_toGQ_mem_gal]; simp [c0, one_mem]
  set u : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D := ⟨_, hu⟩
  have e : (⟨M.S.c * x.1 * M.S.c⁻¹, hx⟩ : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D) = κ M (u * x * u⁻¹) := by
    ext; simp [κ, u, mul_assoc]
  rw [e, hk, map_mul, map_mul, map_inv, mul_comm (ζ u), mul_assoc, mul_inv_cancel, mul_one]

end ArtinGaloisProofs.FrobeniusHeckeCoefficient
