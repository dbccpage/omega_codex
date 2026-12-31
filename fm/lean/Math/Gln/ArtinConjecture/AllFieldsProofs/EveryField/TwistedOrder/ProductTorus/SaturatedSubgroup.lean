import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.TameSplitting.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped An
variable [Algebra (Z2 p) R] [IsDomain R] {M : Loc.Model 𝔈 u.K} {w : Fin N → ℤ} {x : MatRep F.G ν R} {ι : 𝕆 R →+* C}

section
variable (T' : F.Lev)

def cutGen : Set T'.LevelClassGroup :=
  {c | IsOfFinOrder c} ∪ {c | ∃ v' : B.PrimesAboveP F.K, v' ≠ u ∧ ∃ g ∈ (B.place v'.emb).I ⊓ F.G, c = cl F.G T'.set g} ∪
    Set.range fun w : Blk.weil u.K => (cl F.G T'.set (B.dec u.emb (weilToGalois w)))⁻¹ * T'.toCl (B.loc F.K u.emb (weilToGalois w))

def cutBase : Subgroup T'.LevelClassGroup := (Subgroup.closure (cutGen (u := u) T')).topologicalClosure

def satCut : Subgroup T'.LevelClassGroup := (CommGroup.torsion (T'.LevelClassGroup ⧸ cutBase (u := u) T')).comap (QuotientGroup.mk' (cutBase (u := u) T'))

theorem cutGen_le : cutGen (u := u) T' ⊆ satCut (u := u) T' := by
  intro c hc
  have h1 : c ∈ cutBase (u := u) T' := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hc)
  show IsOfFinOrder (QuotientGroup.mk' (cutBase (u := u) T') c)
  have h2 : (QuotientGroup.mk' (cutBase (u := u) T')) c = 1 := by
    rw [QuotientGroup.mk'_apply]; exact (QuotientGroup.eq_one_iff c).2 h1
  rw [h2]
  exact IsOfFinOrder.one

theorem satCut_free : IsMulTorsionFree (T'.LevelClassGroup ⧸ satCut (u := u) T') := by
  have key : ∀ (z : T'.LevelClassGroup ⧸ satCut (u := u) T') (n : ℕ), n ≠ 0 → z ^ n = 1 → z = 1 := by
    intro z n hn hz
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective z
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, satCut, Subgroup.mem_comap, CommGroup.mem_torsion, map_pow] at hz
    rw [QuotientGroup.eq_one_iff, satCut, Subgroup.mem_comap, CommGroup.mem_torsion]
    exact hz.of_pow hn
  refine ⟨fun n hn x y hxy => ?_⟩
  have h1 : (x / y) ^ n = 1 := by rw [div_pow]; exact div_eq_one.2 hxy
  exact div_eq_one.1 (key _ n hn h1)

theorem sat_kill {G : Type} [CommGroup G] [TopologicalSpace G] [T2Space G] [IsMulTorsionFree G] (φ : T'.LevelClassGroup →ₜ* G)
    (h : ∀ c ∈ cutGen (u := u) T', φ c = 1) : ∀ c ∈ satCut (u := u) T', φ c = 1 := by
  have hb : cutBase (u := u) T' ≤ φ.toMonoidHom.ker :=
    Subgroup.topologicalClosure_minimal _ (by rw [Subgroup.closure_le]; intro c hc; exact (MonoidHom.mem_ker).2 (h c hc))
      (by rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage φ.continuous)
  intro c hc
  rw [satCut, Subgroup.mem_comap, CommGroup.mem_torsion] at hc
  obtain ⟨n, hn, hcn⟩ := hc.exists_pow_eq_one
  have h1 : QuotientGroup.mk' (cutBase (u := u) T') (c ^ n) = 1 := by rw [map_pow]; exact hcn
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  have h2 : φ c ^ n = 1 ^ n := by rw [← map_pow, one_pow]; exact (MonoidHom.mem_ker).1 (hb h1)
  exact IsMulTorsionFree.pow_left_injective hn.ne' h2

theorem retr_kills_gen (r : Retr 𝒯 (Gal.wildLev F) T') : ∀ c ∈ cutGen (u := u) T', r.φ c = 1 := by
  rintro c ((hc | ⟨v', hv', g, hg, rfl⟩) | ⟨w, rfl⟩)
  · have hc' : IsOfFinOrder c := hc
    obtain ⟨n, hn, h⟩ := (r.φ.toMonoidHom.isOfFinOrder hc').exists_pow_eq_one
    exact IsMulTorsionFree.pow_left_injective hn.ne' (show r.φ c ^ n = 1 ^ n by rw [one_pow]; exact h)
  · obtain ⟨hI, hG⟩ := Subgroup.mem_inf.1 hg
    have hn : B.place v'.emb ∉ (B.place u.emb).prime F.G := by
      rintro ⟨k, hk, he⟩
      apply hv'
      have e1 : B.place v'.emb = B.place (u.emb * k⁻¹) := by rw [Base.place_mul, inv_inv, he]
      obtain ⟨s, hs⟩ := (Base.place_eq_iff (B := B)).1 e1
      have pv : ∀ v : B.PrimesAboveP F.K, B.pr F.K v.emb = v := fun v => Base.PrimesAboveP.prime_of_embedding_eq v
      rw [← pv v', ← pv u, hs]
      refine (CompatibilityTheory.DoubleCoset.eq _ _ _ _).2 ⟨(B.dec₀ s)⁻¹, Subgroup.inv_mem _ ⟨s, rfl⟩, k, hk, by group⟩
    have hw : B.place v'.emb ∈ (Gal.wildLev F).set \ (B.place u.emb).prime F.G := ⟨Base.place_mem B v'.emb, hn⟩
    have hc : cl F.G T'.set g = T'.toCl ⟨g, hG⟩ := cl_coe ⟨g, hG⟩
    rw [hc]
    exact r.away.triv _ hw ⟨g, hG⟩ (Place.I_le_D _ hI)
  · rw [map_mul, map_inv, (Retr.isAt r).here w, r.here]
    show (𝒯.S₀.π (recip w))⁻¹ * _ = 1
    rw [𝒯.π₀, Torus.π_recip, inv_mul_cancel]

theorem tame_kills_gen : ∀ c ∈ cutGen (u := u) T', c ∈ ArtinAllFields.EF.MC.tameKer (Gal.wildLev F).set ∅ T' := by
  rintro c ((hc | ⟨v', hv', g, hg, rfl⟩) | ⟨w, rfl⟩)
  · simp only [ArtinAllFields.EF.MC.tameKer, Subgroup.mem_iInf]
    intro γ _
    have hc' : IsOfFinOrder c := hc
    obtain ⟨n, hn, h⟩ := (γ.toMonoidHom.isOfFinOrder hc').exists_pow_eq_one
    exact (MonoidHom.mem_ker).2 (IsMulTorsionFree.pow_left_injective hn.ne' (show γ c ^ n = 1 ^ n by rw [one_pow]; exact h))
  · obtain ⟨hI, hG⟩ := Subgroup.mem_inf.1 hg
    simp only [ArtinAllFields.EF.MC.tameKer, Subgroup.mem_iInf]
    intro γ hγ
    rw [MonoidHom.mem_ker]
    have hc : cl F.G T'.set g = T'.toCl ⟨g, hG⟩ := cl_coe ⟨g, hG⟩
    show γ (cl F.G T'.set g) = 1
    rw [hc]
    exact hγ.triv _ (Base.place_mem B v'.emb) ⟨g, hG⟩ (Place.I_le_D _ hI)
  · have e : (cl F.G T'.set (B.dec u.emb (weilToGalois w)))⁻¹ * T'.toCl (B.loc F.K u.emb (weilToGalois w)) = 1 := by
      rw [← cl_coe, Base.coe_loc, inv_mul_cancel]
    show (cl F.G T'.set (B.dec u.emb (weilToGalois w)))⁻¹ * T'.toCl (B.loc F.K u.emb (weilToGalois w)) ∈ _
    rw [e]
    exact Subgroup.one_mem _

theorem satCut_closed : IsClosed (satCut (u := u) T' : Set T'.LevelClassGroup) := by
  have : IsClosed (cutBase (u := u) T' : Set T'.LevelClassGroup) := Subgroup.isClosed_topologicalClosure _
  have hq : Continuous (QuotientGroup.mk' (cutBase (u := u) T')) := QuotientGroup.continuous_mk
  unfold satCut
  rw [Subgroup.coe_comap]
  exact (IsFiniteZpModule.isClosed_torsion (p := p) (G := T'.LevelClassGroup ⧸ cutBase (u := u) T')).preimage hq

theorem satCut_zpFinite : IsFiniteZpModule p (T'.LevelClassGroup ⧸ satCut (u := u) T') := by
  have : IsClosed (satCut (u := u) T' : Set T'.LevelClassGroup) := satCut_closed (u := u) T'
  exact IsFiniteZpModule.quotient _

theorem satCut_retr (r : Retr 𝒯 (Gal.wildLev F) T') : ∀ c ∈ satCut (u := u) T', r.φ c = 1 :=
  sat_kill T' r.φ (retr_kills_gen T' r)

theorem satCut_le_tameKer : satCut (u := u) T' ≤ ArtinAllFields.EF.MC.tameKer (Gal.wildLev F).set ∅ T' := by
  intro c hc
  simp only [ArtinAllFields.EF.MC.tameKer, Subgroup.mem_iInf]
  intro γ hγ
  exact (MonoidHom.mem_ker).2 (sat_kill T' γ (fun c' hc' => by
    have := tame_kills_gen (u := u) T' c' hc'
    simp only [ArtinAllFields.EF.MC.tameKer, Subgroup.mem_iInf] at this
    exact (MonoidHom.mem_ker).1 (this γ hγ)) c hc)

theorem toCl_surj : Function.Surjective T'.toCl := by
  intro c
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨g, rfl⟩

theorem desc_toCl {M : Type} [CommGroup M] {a : F.G →* M} (has : T'.Has a) (g : F.G) : T'.desc a (T'.toCl g) = a g := by
  unfold Fld.Lev.desc
  simp only [has, ↓reduceDIte]
  rfl
end

theorem exists_dRetr_and_has_level (h : Good X (X ⊔ S) x) (deep : S.IsDeep) {a : F.G →* Rˣ} (has : S.Has a) :
    ∀ᶠ T' in mods (Gal.wildLev F) (X ⊔ S), Nonempty (CyclotomicRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') ∧ T'.Has a := by
  have hu : ∀ᶠ T' in mods (Gal.wildLev F) (X ⊔ S) (Gal.wildLev F), Nonempty (TameUnramifiedRetraction 𝒯 (Gal.wildLev F) (X ⊔ S) T') :=
    eventually_mods_nonempty_uRetr₂ h.fld (fun w hw => h.fixed w (Gal.wildLev_le X hw)) (Gal.wildLev_le _) (Gal.wildLev_le _)
  have hd : ∀ᶠ T' in mods (Gal.wildLev F) (X ⊔ S) (Gal.wildLev F), (X ⊔ S).DeepLE T' := eventually_deepLE_mods
  filter_upwards [hu, hd] with T' hT hD
  refine ⟨?_, ?_⟩
  · obtain ⟨r⟩ := hT
    exact ⟨⟨r.1, r.2.2⟩⟩
  · have hST : S ≤ T' := le_sup_right.trans hD.le
    intro g hg
    exact has g (Fld.Lev.clKer_anti S hST hg)

theorem satCut_desc (𝒯 : Torus u.K) (h : Good X (X ⊔ S) x) (deep : S.IsDeep) (l1 : S.L1) (f1 : F.F1) {a : F.G →* Rˣ} (has : S.Has a) (small : ∀ g, (a g).1 - 1 ∈ maximalIdeal R) {e : ℤ}
    (loc : ∀ (v : B.PrimesAboveP F.K) g, a (B.loc F.K v.emb g) = padicIntHom p R ↑(fixingCyclotomicCharacter g ^ if v = u then e else 0)) :
    ∀ᶠ T' in mods (Gal.wildLev F) (X ⊔ S), ∀ c ∈ satCut (u := u) T', T'.desc a c = 1 := by
  filter_upwards [a_split (𝒯 := 𝒯) h deep l1 f1 has small loc, exists_dRetr_and_has_level (𝒯 := 𝒯) h deep has] with T' hs hd c hc
  obtain ⟨⟨r⟩, -⟩ := hd
  obtain ⟨η, ψ, -, hψ, hdesc⟩ := hs r
  rw [hdesc, satCut_retr T' r.1 c hc, hψ c (satCut_le_tameKer T' hc), map_one, one_mul]

end ArtinAllFieldsProofs.RetractionTameTwist
