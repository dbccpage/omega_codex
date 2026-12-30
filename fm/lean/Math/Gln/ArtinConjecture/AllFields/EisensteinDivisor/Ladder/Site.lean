import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SiteVectorFields
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SiteGalois
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev} (σ : Site Th n A S)

theorem exists_larger_level_ready_std (hF : F.IsBase (n + 2) A) (hS : S.IsDeep) : BaseChange₃.HoldsAtLargerLevel S fun T _ => Ready (n + 1) (.std F A) T := EisensteinContinuation₃.exists_larger_level_ready_of_isBase hF rfl hS

theorem ready_mono (h : Ready (n + 1) (.std F A) S) (le : S.DeepLE T) (hT : T.Large) (hi : S.InfOrder S T) :
    Ready (n + 1) (.std F A) T := SiteGal.ready_mono h le hT hi

namespace Site
theorem isLocPt : IsLocPt (.std F A) S σ.𝒜.P := σ.𝒜.isLocPt

theorem existsUnique_hom [CA.IsCNL R] [Algebra O R] {P : GPt F (n + 1) R} (h : IsLocPt (.std F A) S P) :
    ∃! y : σ.𝒜.A →ₐ[O] R, IsLocalHom y.toRingHom ∧ σ.𝒜.P.map y = P := by
  obtain ⟨f, _, rfl⟩ := h.exists_hom
  obtain ⟨y, e, u⟩ := σ.𝒜.existsUnique_hom f
  refine ⟨y, ⟨((local_hom_TFAE y.toRingHom).out 4 1).1 ?_, congrArg (upt ..).map (funext e)⟩,
    fun z ⟨_, q⟩ => u z (RingHom.congr_fun (Y.hom_ext (f := z.toRingHom.comp σ.𝒜.ι) (g := f) q))⟩
  rw [← σ.𝒜.max, ringJacobson_eq_maximalIdeal]
  exact Ideal.map_le_of_le_comap fun a m => by simpa [e] using m

theorem exists_extend (ξ : Derivation ℤ (Y (n + 1) (.std F A) S) (Y (n + 1) (.std F A) S)) :
    ∃ ξ' : Derivation ℤ σ.𝒜.A σ.𝒜.A, ∀ a, ξ' (σ.𝒜.ι a) = σ.𝒜.ι (ξ a) := SiteDer.extend_der σ.𝒜 ξ

theorem isPrime (hc : c = p ∨ c = 0) : (σ.ideal c).IsPrime := by
  obtain e | e := hc
  · exact (InitialPoints₂.faces σ.𝒜 σ.Γ.ready.toClean {0, (Fin.last n).succ} (by rw [Set.image_pair, e]; rfl)).1
  · exact (InitialPoints₂.faces σ.𝒜 σ.Γ.ready.toClean {(Fin.last n).succ} (by simp [Site.ideal, e, -Fin.succ_last])).1
theorem isPrime_I0 : σ.𝒜.AugmentationIdealModP.IsPrime := (σ.𝒜.normal σ.Γ.ready.toClean).1
theorem notMem_ideal : IsDomain σ.𝒜.A ∧ σ.𝒜.P.t (.last n) ≠ 0 ∧ (p : σ.𝒜.A) ∉ σ.ideal 0 ∧
    ∀ j : Fin n, σ.𝒜.P.t j.castSucc ∉ σ.ideal p := by
  have f (s) := InitialPoints₂.faces σ.𝒜 σ.Γ.ready.toClean s rfl
  have k (s i h) := mt ((f s).2.2 i h 1) (f s).1.one_notMem
  have : (⊥ : Ideal σ.𝒜.A).IsPrime := by simpa using (f ∅).1
  exact ⟨.of_bot_isPrime _, by simpa [-Fin.succ_last] using k ∅ (Fin.last n).succ id,
    by simpa [Site.ideal, -Fin.succ_last] using k {(Fin.last n).succ} 0 (Fin.succ_ne_zero _).symm,
    fun j => by simpa [Site.ideal, Set.image_pair, -Fin.succ_last] using k {0, (Fin.last n).succ} j.castSucc.succ (by simp [-Fin.succ_last])⟩

theorem exists_euler (col : Bool) : ∃ ξ, IsSymmetry σ.𝒜.P ξ 1 ∧ (∀ g, (σ.𝒜.P.x g).y.map ξ = edge col (σ.𝒜.P.x g).y) ∧
    ∀ v, (σ.𝒜.P.k v).map ξ = edge col (σ.𝒜.P.k v) := SiteDer.euler σ.isLocPt (SiteDer.full _) col

theorem exists_inner (a : Mat (n + 1) σ.𝒜.A) : ∃ ξ, IsSymmetry σ.𝒜.P ξ 0 ∧
    (∀ g, (σ.𝒜.P.x g).y.map ξ = algebraCommutator σ.𝒜.P.t a (σ.𝒜.P.x g).y) ∧ ∀ v, Wild v → ∃ β ∈ tri (n + 1) _ (up v),
      (σ.𝒜.P.k v).map ξ = triangularAlgebraMul σ.𝒜.P.t a (σ.𝒜.P.k v) + triangularAlgebraMul σ.𝒜.P.t (σ.𝒜.P.k v) β := SiteDer.inner σ.isLocPt (SiteDer.full _) a

theorem sub_notMem {g : F.G} (hg : ¬ IsOfFinOrder (S.toCl g) ∨ ∃ w ∈ S, w ∉ pPlaces p ∧ w.IsFrob F.G g) {i l} (h : i ≠ l) :
    σ.𝒜.P.χ i g - σ.𝒜.P.χ l g ∉ σ.𝒜.AugmentationIdealModP := SiteGal.sub_notMem σ.𝒜 σ.Γ.ready hg h

theorem exists_thin : ∃ Z : F.Prime → Finset F.G, (∀ v, (Z v).card ≤ (n + 2) * (n + 3) + 1 ∧ ∀ g ∈ Z v, g ∈ Dec v) ∧
    ∀ c, c = p ∨ c = 0 → ∀ s, (∀ w (k : ℕ), IsWitnesses Z w → s ∈ σ.ideal c ⊔ σ.𝒜.P.thinIdeal w ⊔ maximalIdeal _ ^ k) →
      s ∈ σ.ideal c := by
  refine (Gal.exists_thin σ.Γ.ready.base).imp fun Z h => ⟨h.1, fun c hc s m => SiteGal.krull fun j => ?_⟩
  obtain ⟨f, e⟩ : ∃ f, (face p (upt (n + 1) (.std F A) S).t f).map σ.𝒜.ι = σ.ideal c := by
    refine hc.elim (fun e => ⟨{none, some (.last n)}, ?_⟩) fun e => ⟨{some (.last n)}, ?_⟩ <;> simp [face, Ideal.map_span, Set.image_pair, Site.ideal, e, Base.P]
  have mx := σ.𝒜.max
  rw [ringJacobson_eq_maximalIdeal] at mx
  obtain ⟨k, W, w, le⟩ := (h.2 _ S σ.Γ.ready.toClean f).2 j
  rw [Finset.inf_eq_iInf, iInf_subtype'] at le
  rw [← e, ← mx, ← Ideal.map_pow, ← Ideal.map_sup]
  refine Ideal.map_mono le (SiteGal.mem_map_iInf σ.𝒜.flat _ fun i => ?_)
  rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_pow, e, mx]
  exact SetLike.le_def.1 (sup_le_sup_right (sup_le_sup_left (SiteGal.thin_le _ σ.𝒜.ι i.1) _) _) (m i k (w i i.2))

theorem domain_C : IsDomain σ.Γ.C ∧ CharZero σ.Γ.C := 
  have := Box.frame_isDomain σ.Γ.coord.isFrame
  ⟨this, charZero_of_inj_zero fun _ z => by_contra fun ne => (SiteGal.nat_eq ((σ.Γ.c.comp σ.𝒜.ι).comp (algebraMap ℤ_[p] _)) ne).elim fun k a =>
    pow_ne_zero k (InitialPoints₂.cmp_p σ.Γ.cmp).1.ne_zero (a.eq_zero_iff.1 z)⟩
theorem dvd_c_iff (d : ℕ) {s} : (d : σ.Γ.C) ∣ σ.Γ.c s ↔ s ∈ σ.ideal d := by
  obtain rfl | ne := eq_or_ne d 0
  · simp [Site.ideal, ← σ.Γ.ker_c]
  obtain ⟨k, a⟩ := SiteGal.nat_eq (σ.𝒜.ι.comp (algebraMap ℤ_[p] _)) ne
  have b : Associated (d : σ.Γ.C) (p ^ k) := by simpa using a.map σ.Γ.c
  have := σ.notMem_ideal.1
  rw [b.dvd_iff_dvd_left, σ.Γ.pow_dvd_c, Site.ideal, Ideal.span_insert, Ideal.span_insert, Ideal.span_singleton_eq_span_singleton.2 a]

variable (H : Hyp Th n)
include H

omit σ in
theorem nonempty (h : Ready (n + 1) (.std F A) S) : Nonempty (Site Th n A S) := by
  obtain ⟨𝒜⟩ : Nonempty (Base O (n + 1) (.std F A) S) := nonempty_base ..
  exact (nonempty_divisorMap_of_isGalois 𝒜 H.one (H.ih h.base.f1 h.deep h.large n le_rfl) h).map (⟨𝒜, ·⟩)
theorem onChain : OnChain Th σ.Γ.x := ⟨σ.Γ.sheet.on, σ.Γ.ready.deep, σ.Γ.ready.large, σ.Γ.generic.2.1⟩
theorem minimal : Minimal S.IsSeedPt σ.Γ.x.centre := σ.Γ.generic.1
theorem domain_X : IsDomain σ.Γ.X ∧ IsNoetherianRing σ.Γ.X ∧ σ.t ≠ 0 := by
  obtain ⟨_, co, -⟩ := σ.Γ.coordX H.one (H.ih σ.Γ.ready.base.f1 σ.Γ.ready.deep σ.Γ.ready.large n le_rfl)
  have := Box.frame_isDomain co.isFrame
  exact ⟨this, inferInstance, (InitialPoints₂.prime_of_frame co.isFrame 1).ne_zero⟩
theorem map_IU_last_eq_span_t : (S.GlobalCharacterIdeal O (Fin.last _)).map σ.Γ.x = .span {σ.t} := σ.Γ.map_IU_last_eq_span_u H.one (H.ih σ.Γ.ready.base.f1 σ.Γ.ready.deep σ.Γ.ready.large n le_rfl)
theorem j_eq_zero {f} : σ.Γ.j f = 0 ↔ σ.t ∣ f := 
  (SetLike.ext_iff.1 (σ.Γ.ker_j H.one (H.ih σ.Γ.ready.base.f1 σ.Γ.ready.deep σ.Γ.ready.large n le_rfl)).1 f).trans Ideal.mem_span_singleton
theorem lead_eq (f) : σ.Γ.lead m (σ.t ^ m * f) = σ.Γ.j f * σ.Γ.diamondElement₂ σ.Γ.a ^ m := 
  σ.Γ.lead_eq H.one (H.ih σ.Γ.ready.base.f1 σ.Γ.ready.deep σ.Γ.ready.large n le_rfl) m f
theorem map_hecke {w} (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) :
    (Th.hecke σ.Γ.x (F.prime w)).map σ.Γ.j = ((σ.𝒜.P.map σ.Γ.c).mat φ).charpolyRev :=
  have r := σ.Γ.ready
  have h := InitialPoints₂.cmp_on σ.Γ.cmp σ.Γ.sends H.one (H.ih r.base.f1 r.deep r.large n le_rfl) r
  ((H.one.atLevel r.large _).hecke_map _ _ (σ.onChain H).on.near h.1 w hw).symm.trans (h.2.2.2 w hw φ hφ)
end Site

end ArtinAllFields.EisensteinLadder
