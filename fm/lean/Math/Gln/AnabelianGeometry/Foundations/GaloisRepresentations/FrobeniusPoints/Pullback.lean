import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusPoints.ConjugatePoints
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.Purity
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open SpecializationOpenStabilizer RigD FrobeniusDegreeDensity PtsA PushforwardCyclotomicCharacter FibrationGenerators
theorem pull_holds : Pull := by
  intro ka kb _ _ _ l _ A B _ _ _ _ _ _ f a b R hb hA hB hd hR
  have := hb.1
  have := hB.2.1
  obtain ⟨ψ, hψ⟩ := exists_extension_comp_eq_of_isIntegral (algebraMap A (Ab A)) (fun x y h => inj (congrArg Subtype.val h)) Algebra.IsIntegral.isIntegral ((algebraMap B (FractionFieldClosure B)).comp (f : A →+* B))
  have h0 : ∀ x, ψ (algebraMap A _ x) = algebraMap B _ (f x) := RingHom.congr_fun hψ
  let t : Ab A →+* Ab B := ψ.codRestrict _ fun x => IsIntegral.map_of_comp_eq (f : A →+* B) ψ hψ.symm (Algebra.IsIntegral.isIntegral x)
  let G : Subgroup (FractionFieldGaloisGroup A × FractionFieldGaloisGroup B) :=
    { carrier := {p | ∀ x, ψ (ab p.1 x) = p.2 (ψ x)}
      mul_mem' := fun {p q} hp hq x => by rw [Prod.fst_mul, ab_mul, hp, hq]; rfl
      one_mem' := fun _ => rfl
      inv_mem' := fun {p} hp x => p.2.injective (by rw [← hp, ← ab_mul]; simp [ab_one]) }
  have hc : IsClosed (G : Set (FractionFieldGaloisGroup A × FractionFieldGaloisGroup B)) := by
    have : (G : Set (FractionFieldGaloisGroup A × FractionFieldGaloisGroup B)) = ⋂ x : Ab A, (fun p => (p.1 x, p.2 (ψ x))) ⁻¹' {y | ∃ h, ψ ⟨y.1, h⟩ = y.2} :=
      Set.ext fun p => Iff.trans (forall_congr' fun x => ⟨fun h => ⟨_, h⟩, fun h => h.2⟩) Set.mem_iInter.symm
    rw [this]
    exact isClosed_iInter fun x => isOpen_compl_iff.1 ((((lc x.1).comp_continuous continuous_fst).prodMk ((lc (ψ x)).comp_continuous continuous_snd)) _ᶜ)
  have : CompactSpace G := isCompact_iff_compactSpace.1 hc.isCompact
  have nz : ∀ z : B →ₐ[ka] kb, z b ≠ 0 → z.comp f a ≠ 0 := fun z hz e => hz (eq_zero_of_zero_dvd (e ▸ map_dvd z hd))
  have fr : ∀ (p : G) n (z : B →ₐ[ka] kb), Frb z n p.1.2 → Frb (z.comp f) n p.1.1 := fun p n z ⟨ph, h1, h2⟩ =>
    Frb_iff_exists_ringHom.2 ⟨ph.comp t, fun x => (congrArg ph (Subtype.ext (h0 x))).trans (h1 _), fun x => h2 (t x) (t _) (p.2 x).symm⟩
  have hs : Function.Surjective ((MonoidHom.snd _ _).comp G.subtype) := fun g => by
    obtain ⟨g', h⟩ := conj hA ψ ((g : FractionFieldClosure B →+* FractionFieldClosure B).comp ψ) (fun r => by simp [h0, galois_apply_algebraMap]) (by
      rw [h0, map_ne_zero_iff _ inj]; exact ne_zero_of_dvd_ne_zero hB.1 hd)
    exact ⟨⟨(g', g), h⟩, rfl⟩
  obtain ⟨ρ, c1, c2, hρ⟩ := desc _ hs (continuous_snd.comp continuous_subtype_val) (R.ρ.comp ((MonoidHom.fst _ _).comp G.subtype)) (fun p (hp : p.1.2 = 1) => by
    obtain ⟨-, -, z, hz, -⟩ := GenericPurity.pt_ex hb hB.1
    obtain ⟨ph, h⟩ := RigE.exists_absoluteIntegralClosure_extension hb z
    exact hR _ (nz z hz) _ (fr p 0 z (Frb_iff_exists_ringHom.2 ⟨ph, h, by simp [hp, ab_one]⟩))) fun i j => finiteExtensionValued_comp (GenericPurity.gm R i j) (k := fun p : G => p.1.1) (continuous_fst.comp continuous_subtype_val)
  have hu : LadicGaloisSystem.Unr ⟨R.d, ρ, c1, c2⟩ kb ka b := fun z hz => hs.forall.2 fun p h => (hρ p).trans (hR _ (nz z hz) _ (fr p 0 z h))
  refine ⟨_, hu, ⟨rfl, hs.forall.2 fun p => ⟨p.1.1, congrArg Units.val (hρ p)⟩⟩, fun n _ z hz hr => ?_⟩
  obtain ⟨ph, h⟩ := RigE.exists_absoluteIntegralClosure_extension hb z
  obtain ⟨g, hg⟩ := exF hB ⟨hz, hr⟩ ph h
  obtain ⟨p, rfl⟩ := hs g
  have hg := Frb_iff_exists_ringHom.2 ⟨ph, h, hg⟩
  rw [PtsA.ev hB hz hg hu, PtsA.ev hA (nz z hz) (fr p n z hg) hR]
  exact congrArg (fun x : GL (Fin R.d) (PadicAlgCl l) => x.val.charpoly.roots) (hρ p⁻¹)
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
