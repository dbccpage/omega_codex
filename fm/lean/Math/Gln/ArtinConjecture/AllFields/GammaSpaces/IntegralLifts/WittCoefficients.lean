import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.Canonical
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Layer
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Defs
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum
open ArtinAllFields.Cx IntegralLifts
open ArtinAllFields.SphereSpectrum.Pat (IsRed Integral)
variable {p j N : ℕ} [Fact p.Prime] [NeZero N]

namespace IntegralLifts
section
variable {K R R' G J B : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Group G] [MulSemiringAction G K] [SmallCategory J] [CommGroup B]
  {X : Side p K} {S : Set (Pl K)} {U U' : J → Type} [∀ j, AddCommGroup (U j)] [∀ j, Module R (U j)] [∀ j, AddCommGroup (U' j)] [∀ j, Module R' (U' j)]
  (V : Vals N K R G U) (V' : Vals N K R' G U') (β : B →* R) (β' : B →* R')

structure IsPointwiseCompatibleMap (g : ∀ i, U i → U' i) : Prop where
  σ : ∀ {i k} (φ : i ⟶ k), V'.σ φ = V.σ φ
  zero : ∀ i, g i 0 = 0
  mem : ∀ i, ∀ f ∈ V.π i, g i ∘ f ∈ V'.π i
  nat : ∀ {i k} (φ : i ⟶ k) b w, g k (β b • V.map φ w) = β' b • V'.map φ (g i w)

variable (X S) in
abbrev sy (A : Set (Pos K)) (i : J) := X.sys (ArtinAllFields.Cx.coef S (cong p K N) (V.π i)) A

variable {V V' β β'} {A : Set (Pos K)}

theorem IsPointwiseCompatibleMap.sub {g} (h : IsPointwiseCompatibleMap V V' β β' g) {i L f} : f ∈ ArtinAllFields.Cx.coef S L (V.π i) → g i ∘ f ∈ ArtinAllFields.Cx.coef S L (V'.π i)
  | ⟨a, b, c, C, k, e⟩ => ⟨fun x => h.mem i _ (a x), fun u m x => congrArg (g i) (b u m x), c.mono fun _ t x => congrArg (g i) (t x), C, k,
      fun x m => (congrArg (g i) (e x m)).trans (h.zero i)⟩

theorem act_of (h : IsGalLev G X S) (hA) {i k} (φ : i ⟶ k) (c : R) {s f} (n : s ≠ []) (m : f ∈ (sy X S V A i).sub s) :
    c • (V.chains h A hA).map φ ((sy X S V A i).of s f) = (sy X S V A k).of (s.map (vertexEmbeddingMap (gal K (V.σ φ)))) (c • V.fn φ f) ∧
      c • V.fn φ f ∈ (sy X S V A k).sub s :=
  have t := h.isMap_sys (V.mem φ) hA
  ⟨(congrArg (c • ·) (t.map_of m)).trans (((Sys.isCo_of _).lin _).smul c _ (t.sub s n f m)).symm, Submodule.smul_mem _ c (t.sub s n f m)⟩

theorem IsPointwiseCompatibleMap.act {g} (w : IsPointwiseCompatibleMap V V' β β' g) (h : IsGalLev G X S) (hA) {i k} (φ : i ⟶ k) (b : B) {s f} (n : s ≠ []) (m : f ∈ (sy X S V A i).sub s) :
    (sy X S V' A k).of (s.map (vertexEmbeddingMap (gal K (V.σ φ)))) (g k ∘ (β b • V.fn φ f)) = β' b • (V'.chains h A hA).map φ ((sy X S V' A i).of s (g i ∘ f)) := by
  rw [(act_of h hA φ _ n (w.sub m)).1]
  unfold Vals.fn
  rw [w.σ]
  exact congrArg _ (funext fun _ => w.nat φ b _)

variable (X S A) in
theorem IsPointwiseCompatibleMap.exists_map {g : ∀ i, U i →+ U' i} (w : IsPointwiseCompatibleMap V V' β β' fun i => g i) (i) : ∃ r : (sy X S V A i).Ch →+ (sy X S V' A i).Ch,
    ∀ s, ∀ f ∈ (sy X S V A i).sub s, r ((sy X S V A i).of s f) = (sy X S V' A i).of s (g i ∘ f) :=
  HomotopyColimitChains.add_desc X.valid_sys (fun s f => (sy X S V' A i).of s (g i ∘ f)) (by simp)
    (fun s a x b y => by rw [map_comp_add]; exact ((sy X S V' A i).isCo_of.lin s).add _ (w.sub x) _ (w.sub y))
    (fun s a z => Sys.of_null fun x m => (congrArg (g i) (z x m)).trans (w.zero i))
    fun γ s a m => (sy X S V' A i).isCo_of.inv γ s _ (w.sub m) (X.valid_sys.sub_act γ s _ (w.sub m))

variable [Algebra (ZMod p) R] [Algebra (ZMod (p ^ j)) R'] [∀ i, Mean p (U i)] [∀ i, Module (ZMod p) (U i)] [Stable p]

theorem integral_vals (me : (V.scalars β).HasMeans p) (h : IsGalLev G X S) (pr : V.IsProj X S) (hA) {τ ρ} (wτ : IsPointwiseCompatibleMap V V' β β' τ) (wρ : IsPointwiseCompatibleMap V' V β' β ρ)
    (sec : ∀ i w, ρ i (τ i w) = w) (add : ∀ i a b, τ i (a + b) = binom p j a b (τ i)) (r : ∀ i, (sy X S V' A i).Ch →+ (sy X S V A i).Ch)
    (e : ∀ i s, ∀ f ∈ (sy X S V' A i).sub s, r i ((sy X S V' A i).of s f) = (sy X S V A i).of s (ρ i ∘ f))
    (ker : ∀ i x, r i x = 0 → ∃ y : (sy X S V' A i).Ch, p • y = x) (flat : ∀ i (x : (sy X S V' A i).Ch), p • x = 0 → ∃ y : (sy X S V' A i).Ch, p ^ (j - 1) • y = x) :
    Integral (me.obj h pr A hA).lift ((V'.chains h A hA).cx (p ^ j) β') ((V.chains h A hA).cx p β) (fun c => r c.1) fun _ x => x := by
  have sq (i s f) (m : f ∈ (sy X S V A i).sub s) : r i ((sy X S V' A i).of s (τ i ∘ f)) = (sy X S V A i).of s f :=
    (e i s _ (wτ.sub m)).trans (congrArg _ (funext fun _ => sec i _))
  have hom (i) : IsHom 0 (r i) := ⟨fun n x => Sys.mem_of_deg (r i) fun s f m l => e i s f m ▸ Sys.of_mem (by omega),
    Sys.Ch.ind (fun s f m => by
      rw [e i s f m, X.valid_sys.d_of m, X.valid_sys.d_of (wρ.sub m)]; exact (hom_cob _ _ fun t _ _ => e i t f m).symm)
      fun x y a b => by simp only [map_add, a, b]⟩
  have nat {i k} (φ : i ⟶ k) (b : B) : ∀ x, r k (β' b • (V'.chains h A hA).map φ x) = β b • (V.chains h A hA).map φ (r i x) :=
    Sys.Ch.ind' (by simp only [map_zero, smul_zero]) (fun s n f m => by
      have t := act_of h hA φ (β' b) n m
      rw [t.1, e _ (s.map _) _ t.2, e i s f m]; exact wρ.act h hA φ b n m) fun x y a b => by rw [map_add, smul_add, map_add, a, b, map_add, map_add, smul_add]
  have surj (i) : ∀ y, y ∈ (r i).range := Sys.Ch.ind (fun s f m => ⟨_, sq i s f m⟩) fun _ _ => add_mem
  have hr : IsRed ((V'.chains h A hA).cx (p ^ j) β') ((V.chains h A hA).cx p β) fun c => r c.1 :=
    ⟨⟨fun c => hom c.1, fun φ => nat φ.1 φ.2⟩, fun c => surj c.1, fun c => ker c.1, fun c => flat c.1⟩
  have te (c : J × SingleObj B) (s) : IsTeich p j ((sy X S V A c.1).sub s).toAddSubgroup ((sy X S V A c.1).null s : Set _)
      fun f => (sy X S V' A c.1).of s (τ c.1 ∘ f) := by
    have l := ((sy X S V' A c.1).isCo_of.lin s).add
    refine .of_addOn (τ := fun f => τ c.1 ∘ f) (meanClosed_coef (me.closed c) _ _) (binom_pi (add c.1)) ((sy X S V' A c.1).sub s).toAddSubgroup _
      (fun _ m => wτ.sub m) l fun a x b y z => ?_
    have := l _ (sub_mem (wτ.sub x) (wτ.sub y)) _ (wτ.sub y)
    rwa [sub_add_cancel, Sys.of_null (Φ := sy X S V' A c.1) (s := s) (a := τ c.1 ∘ a - τ c.1 ∘ b)
      fun t m => sub_eq_zero.2 (congrArg (τ c.1) (sub_eq_zero.1 (z t m))), zero_add] at this
  refine integral_of_isKan (.isKan_id_of_quasiIso (me.isMap_chains h A hA) fun _ => quasiIso_id) (me.sph_obj h pr A hA) hr (.id _) ?_
  refine integral_canonicalLift (E := (V'.chains h A hA).cx (p ^ j) β') (A := fun c : J × SingleObj B => GA K N → U c.1)
    (η := fun c s f => (sy X S V' A c.1).of s (τ c.1 ∘ f)) (me.layerChainDiagram h A hA) hr (me.isMap_chains h A hA)
    ⟨fun _ _ => Sys.of_nil, fun c s _ => te c.j s, fun _ _ _ _ => Sys.of_mem (by simp), fun {i k} φ s n f m => ?_,
      fun _ _ _ _ m => X.valid_sys.d_of (wτ.sub m)⟩ fun c => sq c.1
  have t := wτ.sub (act_of (V := V) h hA φ.2.1 (β φ.2.2) n m).2
  have u := ((sy X S V' A k.j.1).isCo_of.inv φ.1 (s.map (vertexEmbeddingMap (gal K (V.σ φ.2.1)))) _ t (X.valid_sys.sub_act φ.1 _ _ t)).trans (wτ.act h hA φ.2.1 φ.2.2 n m)
  rw [List.map_map] at u
  exact u
end

open ArtinAllFields.SphereSpectrum.Lim (TruncatedWittQuotient)
open MonoidAlgebra

variable (p j) in
theorem exists_teich_groupRing [NeZero j] (k Δ : Type) [Field k] [CharP k p] [PerfectRing k p] [CommGroup Δ] :
    ∃ τ : MonoidAlgebra k Δ → MonoidAlgebra (TruncatedWittQuotient p j k) Δ, τ 0 = 0 ∧ (∀ x, mapRingHom Δ (SphereSpectrum.Lim.TruncatedWittQuotient.red p j k) (τ x) = x) ∧
      (∀ b x, τ (SphereSpectrum.Pat.mono Δ k b * x) = SphereSpectrum.Lim.TruncatedWittQuotient.monos p j k Δ b * τ x) ∧ ∀ a b, τ (a + b) = binom p j a b τ := by
  let π := SphereSpectrum.Lim.TruncatedWittQuotient.mk p j k
  let t : k →* TruncatedWittQuotient p j k := π.toMonoidHom.comp (WittVector.teichmuller p)
  have t0 : t 0 = 0 := by simp [t]
  have z : π (p ^ j) = 0 := Ideal.Quotient.mk_singleton_self _
  rw [map_pow, map_natCast] at z
  have add := teich_ring z t fun a b => by
    let x : WittVector p k := .teichmuller p (a + b) - (.teichmuller p a + .teichmuller p b)
    have : WittVector.constantCoeff x = 0 := by rw [map_sub, RingHom.map_add]; exact sub_self (a + b)
    simpa [t, x] using map_dvd π (Ideal.mem_span_singleton.1 (x.mem_span_p_iff_coeff_zero_eq_zero.2 this))
  obtain ⟨τ, e⟩ : ∃ τ : MonoidAlgebra k Δ → MonoidAlgebra (TruncatedWittQuotient p j k) Δ, ∀ x g, (τ x).coeff g = t (x.coeff g) :=
    ⟨fun x => ⟨x.coeff.mapRange t t0⟩, fun _ _ => rfl⟩
  refine ⟨τ, ?_, fun x => ?_, fun b x => ?_, fun a b => ?_⟩ <;> ext g
  · exact (e _ _).trans t0
  · exact congrArg (SphereSpectrum.Lim.TruncatedWittQuotient.red p j k) (e x g)
  · change (τ (single b.1 b.2.1 * x)).coeff g = (single b.1 (t b.2.1) * τ x).coeff g
    simp [e]
  · refine (e _ _).trans ((add _ _).trans (Eq.trans ?_ (map_binom (.mk' (·.coeff g) fun _ _ => rfl) a b τ).symm))
    simp only [AddMonoidHom.mk'_apply, e]
    exact (binom_comp (f := fun x : MonoidAlgebra k Δ => x.coeff g) (coeff_mean · g) t a b).symm

end IntegralLifts

open ArtinAllFields.SphereSpectrum.Lim (TruncatedWittQuotient)
variable {n c₀ i : ℕ} {K : ℕ → Type} [∀ k, Field (K k)] [∀ k, NumberField (K k)] {X : ∀ k, Side p (K k)} {S : ∀ k, Set (Pl (K k))}
  {k E Δ Q B C α : Type} [Field k] [CharP k p] [PerfectRing k p] [Preorder C] [CommGroup Δ] [CommGroup Q] {ι : ∀ k, E → K k} {g : MulAut Q}
  {τ : ∀ k, SphereSpectrum.Torus (K k) N →* Δ × Q} {la : ∀ i, (Af (K i))ˣ → α → k × Δ} (T : SphereSpectrum.Stage n X S ι g c₀ τ la) (l : i ≤ n) (U : Levels C g) (V : LatMap p B g n)

abbrev stageSys (P : Type) [CommRing P] := letI := T.act; sy (X i) (S i) (T.vals l U V (MonoidAlgebra.of P Δ).toHomUnits) .univ

theorem integral_stage [NeZero j] [Algebra (ZMod p) k] [Algebra (ZMod (p ^ j)) (TruncatedWittQuotient p j k)] [Stable p] (pr)
    (r : ∀ c, (stageSys T l U V (TruncatedWittQuotient p j k) c).Ch →+ (stageSys T l U V k c).Ch)
    (e : ∀ c s, ∀ f ∈ (stageSys T l U V (TruncatedWittQuotient p j k) c).sub s, r c (Sys.of _ s f) = Sys.of _ s fun a q => MonoidAlgebra.mapRingHom Δ (SphereSpectrum.Lim.TruncatedWittQuotient.red p j k) (f a q))
    (ker : ∀ c x, r c x = 0 → ∃ y, p • y = x) (flat : ∀ c (x : (stageSys T l U V (TruncatedWittQuotient p j k) c).Ch), p • x = 0 → ∃ y, p ^ (j - 1) • y = x) :
    letI := T.act
    Integral ((T.hasMeans l U V).obj (T.galLev i l) pr .univ).lift
      ((T.chains l U V (MonoidAlgebra.of (TruncatedWittQuotient p j k) Δ).toHomUnits .univ).cx (p ^ j) (SphereSpectrum.Lim.TruncatedWittQuotient.monos p j k Δ))
      ((T.chains l U V (MonoidAlgebra.of k Δ).toHomUnits .univ).cx p (SphereSpectrum.Pat.mono Δ k)) (fun c => r c.1) fun _ x => x := by
  let _ := T.act
  obtain ⟨t, z, sec, mul, add⟩ := exists_teich_groupRing p j k Δ
  have pw {R R' : Type} [CommRing R] [CommRing R'] {χ : Δ →* Rˣ} {χ' : Δ →* R'ˣ} {β : Δ × kˣ →* R} {β' : Δ × kˣ →* R'} (t : R → R') (z : t 0 = 0)
      (h : ∀ b x, t (β b * x) = β' b * t x) (a : ∀ x, β (x, 1) = χ x) (b : ∀ x, β' (x, 1) = χ' x) :
      IsPointwiseCompatibleMap (T.vals l U V χ) (T.vals l U V χ') β β' fun _ w => t ∘ w :=
    have k (x y) : χ' x * t y = t (χ x * y) := by rw [← a, ← b, h]
    ⟨fun _ => rfl, fun _ => funext fun _ => z, fun _ f m b u v x => funext fun q => (k _ _).trans (congrArg t (congrFun (m b u v x) q)),
      fun _ b _ => funext fun _ => h b _⟩
  have one (x : Δ) : SphereSpectrum.Lim.TruncatedWittQuotient.monos p j k Δ (x, 1) = (MonoidAlgebra.of (TruncatedWittQuotient p j k) Δ).toHomUnits x :=
    congrArg (MonoidAlgebra.single x) (SphereSpectrum.Lim.TruncatedWittQuotient.teich p j k).map_one
  exact integral_vals (T.hasMeans l U V) (T.galLev i l) pr (.inr rfl) (pw t z mul (fun _ => rfl) one)
    (pw (MonoidAlgebra.mapRingHom Δ (SphereSpectrum.Lim.TruncatedWittQuotient.red p j k)) (map_zero _) (fun b x => (map_mul _ _ _).trans
      (congrArg (· * _) (MonoidAlgebra.mapRingHom_single _ _ _))) one fun _ => rfl) (fun _ _ => funext fun _ => sec _) (fun _ => binom_pi add) r e ker flat

end ArtinAllFields.GammaSpaceModel
