import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.KuriharaRatio.Stationary
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Chebotarev
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Transfer
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
noncomputable section
namespace ArtinAllFields.EF.MC.GreenLemmaOverField.KuriharaRatioStationary
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Gal
open scoped PowerSeries Matrix Det
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ι Λ Λ' R A G : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [IsCNL Λ'] [PComplete p Λ'] [CommRing R] [CommRing A] {ρ : MatRep F.G ι Λ} {ρ' : MatRep F.G ι Λ'}
  {S T : F.Lev} {q : F.Prime} {f : Λ →+* A} {f' : Λ' →+* A} {c c' : Conds B F ι A} {t : Bool} {j : Blk.Unr p →+* R} {x : MatRep F.G ι R}

structure Eig (Y : Matrix ι ι A) (e ℓ : ι → A) : Prop where
  fix : Y *ᵥ e = e
  unit : IsUnit (ℓ ⬝ᵥ e)
  onto : ∀ w, ℓ ⬝ᵥ w = 0 → ∃ v, Y *ᵥ v - v = w

open Matrix in
theorem eig_map {k : Type} [Field k] (r : R →+* k) (a : R →+* A) (un : ∀ b, r b ≠ 0 → IsUnit (a b)) {Y : Matrix ι ι R} {e ℓ} (he : Y *ᵥ e = e) (hℓ : ℓ ᵥ* Y = ℓ)
    (ne : r (ℓ ⬝ᵥ e) ≠ 0) (s : r (Y.charpoly.derivative.eval 1) ≠ 0) : Eig (Y.map a) (a ∘ e) (a ∘ ℓ) := by
  have fix {A : Type} [CommRing A] (a : R →+* A) : Y.map a *ᵥ a ∘ e = a ∘ e := funext fun i => by rw [← a.map_mulVec, he]; rfl
  have key {A : Type} [CommRing A] (a : R →+* A) (u : IsUnit (a (ℓ ⬝ᵥ e))) {v w} (h : a.mapMatrix (Y - 1 + vecMulVec e ℓ) *ᵥ v = w) (z : a ∘ ℓ ⬝ᵥ w = 0) :
      a ∘ ℓ ⬝ᵥ v = 0 ∧ Y.map a *ᵥ v - v = w := by
    have l : a ∘ ℓ ᵥ* Y.map a = a ∘ ℓ := funext fun i => by rw [← a.map_vecMul, hℓ]; rfl
    rw [map_add, map_sub, map_one, show a.mapMatrix (vecMulVec e ℓ) = vecMulVec (a ∘ e) (a ∘ ℓ) from Matrix.ext fun _ _ => a.map_mul _ _, add_mulVec, sub_mulVec,
      one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, RingHom.mapMatrix_apply] at h
    rw [← h, dotProduct_add, dotProduct_sub, dotProduct_mulVec, l, sub_self, zero_add, dotProduct_smul, ← a.map_dotProduct, smul_eq_mul, u.mul_left_eq_zero] at z
    exact ⟨z, by simpa [z] using h⟩
  have := un (Y - 1 + vecMulVec e ℓ).det fun z => by
    obtain ⟨v, n, z⟩ := exists_mulVec_eq_zero_iff.2 ((r.map_det _).symm.trans z)
    obtain ⟨z, h⟩ := key r ne.isUnit z (dotProduct_zero _)
    rw [r.map_dotProduct] at ne
    obtain ⟨t, h⟩ := ChebotarevFrobenius.line (by rwa [charpoly_map, Polynomial.derivative_map, Polynomial.eval_one_map]) n (sub_eq_zero.1 h) (fix r)
    exact ne (by rw [← h, dotProduct_smul, z, smul_zero])
  rw [a.map_det, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit] at this
  exact ⟨fix a, by rw [← a.map_dotProduct]; exact un _ ne, fun w z => (this w).imp fun _ h => (key a (un _ ne) h z).2⟩

theorem slopes (h : ρ.IsRep Λ S.set) (eq : S = T.add q.place) (deep : Deep q) (out : q ∉ T.primes) (cyc : IsCycles f ρ c) {I : Type} (φ : A →+* R) (d : I → A → R)
    (add : ∀ i a b, d i (a + b) = d i a + d i b) (mul : ∀ i a b, d i (a * b) = d i a * φ b + φ a * d i b) (μ : I → F.G → R) (Y : F.G → Matrix ι ι R)
    (val : ∀ g, F.ε g = 1 → ∀ a b, φ (f (ρ g a b)) = Y g a b ∧ ∀ i, d i (f (ρ g a b)) = μ i g * Y g a b) (one : Y (tau q) = 1) {e ℓ w} (eig : Eig (Y (frob q)) e ℓ)
    {s : R} (k : IsGreen ρ T q (φ.comp f) (c.map φ) (s • e) w) (i l) (lτ : μ l (tau q) = 0) (lφ : μ l (frob q) = 1) :
    ℓ ⬝ᵥ e * s * d i (xi f ρ S c) = (μ i (frob q) * (ℓ ⬝ᵥ e * s) - μ i (tau q) * ℓ ⬝ᵥ w) * d l (xi f ρ S c) := by
  subst eq
  have vτ := val (tau q) (show eps p (tau q) = 1 from Place.eps_eq_one_of_mem_I deep.not_wild deep.marked.isTau.1.1)
  have vφ := val (frob q) (((isFrob_frob q).isDeep_iff deep.not_wild).1 deep)
  obtain ⟨v, hv⟩ := eig.onto ((μ i (tau q) * ℓ ⬝ᵥ e) • w - (μ i (tau q) * ℓ ⬝ᵥ w) • e) (by simp [mul_right_comm])
  refine sub_eq_zero.1 (slope h deep out cyc φ (.mk' (fun a => ℓ ⬝ᵥ e * s * d i a - (μ i (frob q) * (ℓ ⬝ᵥ e * s) - μ i (tau q) * ℓ ⬝ᵥ w) * d l a)
    fun a b => by simp only [add]; ring) (fun a b => by simp only [AddMonoidHom.mk'_apply, mul]; ring) (s := μ i (tau q) * ℓ ⬝ᵥ e * s) (t := μ i (tau q) * ℓ ⬝ᵥ w) (v := v)
    (fun a b => one ▸ (vτ a b).1) (fun a b => (vφ a b).1) (fun a b => by simp only [AddMonoidHom.mk'_apply, vτ, lτ]; ring)
    (fun a b => by simp only [AddMonoidHom.mk'_apply, vφ, lφ]; ring) eig.fix eig.unit ?_)
  rw [add_sub_right_comm, hv, sub_add_cancel, mul_smul _ s]; exact k.smul _

variable [IsCNL R] [PComplete p R] [IsCNL A] {f₀ : R →+* A}

variable (t j x f₀ ρ f c) in
structure Spc : Prop where
  hom : ∃ e : Λ →+* R, IsLocalHom e ∧ f = f₀.comp e ∧ ρ.map e = x
  edge : ∀ v : B.PrimesAboveP F.K, FromEdge j f₀ (cpt x v)
  pos : ∀ v, IsPos t j f₀ (cpt x v) (c v)

theorem Spc.pull (a : Spc ρ f c t j x f₀) (φ : Λ' →+* Λ) (_ : IsLocalHom φ) (e : ρ'.map φ = ρ) (ef : ∀ y, f' y = f (φ y)) : Spc ρ' f' c t j x f₀ := by
  obtain ⟨⟨g, _, rfl, rfl⟩, ed, pos⟩ := a
  exact ⟨⟨g.comp φ, inferInstance, RingHom.ext ef, e ▸ rfl⟩, ed, pos⟩

section
variable (a : Spc ρ f c t j x f₀) (b : Spc ρ' f' c' t j x f₀)
include a b
theorem Spc.spanned (v i) : Spanned f₀ (cpt x v) (c v) (c' v i) := ((a.edge v).isForm_iff F.odd (a.pos v)).1 ((b.pos v).form i)

theorem Spc.green (h : ρ.IsRep Λ (T.add q.place).set) (h' : ρ'.IsRep Λ' (T.add q.place).set) {e w} (k : IsGreen ρ T q f c e w) : IsGreen ρ' T q f' c' e w := by
  obtain ⟨φ, _, rfl, rfl⟩ := a.hom
  obtain ⟨φ', _, rfl, eq⟩ := b.hom
  rw [← green_map h', eq]
  exact green_spanned (h.localHom φ) (fun v => (a.edge v).regular) (a.spanned b) ((green_map h φ).2 k)

theorem Spc.dvd (h : ρ.IsRep Λ T.set) (h' : ρ'.IsRep Λ' T.set) (ne : (tames T).Nonempty) : xi f ρ T c ∣ xi f' ρ' T c' := by
  obtain ⟨φ, _, rfl, rfl⟩ := a.hom
  obtain ⟨φ', _, rfl, eq⟩ := b.hom
  obtain ⟨u, e⟩ := xi_map (B := B) h ne φ
  obtain ⟨u', e'⟩ := xi_map (B := B) h' ne φ'
  choose M hM using a.spanned b
  rw [← eq] at b
  rw [← (u'.isUnit.map f₀).dvd_mul_left, ← e' A f₀ c' fun v => (b.pos v).cycle, eq, xi_change (h.localHom φ) ne (fun v => (a.edge v).regular) M hM,
    e A f₀ c fun v => (a.pos v).cycle]
  exact (dvd_mul_left _ _).mul_left _
end

variable (x) in
def inf : MatRep F.G ι R⟦X⟧ := (x.base R⟦X⟧).twist ((onePow R).comp (unitLog₂.comp F.ε))

variable (t j x) in
abbrev At (ρ : MatRep F.G ι Λ) (f : Λ →+* 𝕆 R) (c : Conds B F ι (𝕆 R)) : Prop := Spc ρ f c t (PowerSeries.C.comp j) (inf x) (𝕆.of R)

theorem at_twist_utw [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (h : Small S x) (π : F.G →ₜ* G) {χ : G →* Rˣ} (s : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R)
    (c : Conds B F ι (𝔸 R G)) (pos : ∀ v, IsPos t ((algebraMap R _).comp j) (inc R G) (cpt (universalTwist F.ε π.toMonoidHom x) v) (c v)) :
    At t j (x.twist (χ.comp π.toMonoidHom)) (universalTwist F.ε π.toMonoidHom x) ((evAt χ).comp (inc R G)) (c.map (evAt χ)) := by
  have s' (g) : ((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp χ g).1 - 1 ∈ maximalIdeal (𝕆 R) :=
    𝕆.maximalIdeal_eq.ge (by simpa using Ideal.mem_map_of_mem (algebraMap R (𝕆 R)) (s g))
  have a₁ (r : 𝕆 R) : evAt χ (algebraMap _ _ r) = r := ArtinAllFields.Pt.ofChr_algebraMap ..
  have a₂ (g) : evAt χ (Iwasawa.of _ g) = algebraMap R _ (χ g) := ArtinAllFields.Pt.ofChr_of _ (Det.small p s') g
  generalize evAt χ = a at a₁ a₂
  have : IsLocalHom a := Det.isLocal (p := p) (fun g => a₂ g ▸ s' g) fun r u => a₁ r ▸ u
  obtain ⟨e, l, e₁, e₂⟩ := Det.exists_hom (p := p) (RingHom.id R⟦X⟧) (fun _ => id) ((Units.map (PowerSeries.C (R := R)).toMonoidHom).comp χ)
    fun g u => s g (by simpa using u.map PowerSeries.constantCoeff)
  have sq : a.comp (inc R G) = (𝕆.of R).comp e := Det.hom_ext (p := p) (fun g => by rw [RingHom.comp_apply, inc, Iwasawa.mapCoeff_of, a₂]; exact s' g)
    (fun r => by simp [inc, a₁, e₁]) fun g => by simp [inc, a₂, e₂]
  have ej : e.comp ((algebraMap R (𝕀 R G)).comp j) = PowerSeries.C.comp j := RingHom.ext fun y => e₁ (.C (j y))
  have er : (universalTwist F.ε π.toMonoidHom x).map e = inf (x.twist (χ.comp π.toMonoidHom)) := MonoidHom.ext fun g => Matrix.ext fun i k => by
    rw [MatRep.map_apply, Matrix.map_apply, Tr.universalTwist_apply_eq_of_mul_onePow, map_mul, e₁, e₂]; simp [inf, mul_left_comm]
  rw [At, ← er, ← ej]
  exact ⟨⟨e, l, sq, rfl⟩, fun v => ((Det.edge h π v).fromEdge _).map e a sq, fun v => (pos v).mapLocal e a sq⟩

variable [Fact (7 ≤ p)] {u : B.PrimesAboveP F.K} {𝒯 : Companions₂.Torus u.K} (r : Companions₂.Retr 𝒯 S T) (m : An.Two.Maps 𝒯.E R 𝒯.d)

theorem rep_tw : (r.rep x).map (An.Two.Aux.tw R 𝒯.d) = universalTwist F.ε (r.φ.comp T.toCl).toMonoidHom x := MonoidHom.ext fun g => Matrix.ext fun i k => by
  have : r.rep x g i k = Iwasawa.of _ (r.φ (T.toCl g)) *
    algebraMap R⟦X⟧ (𝕀 R 𝒯.G) (onePow R (unitLog₂ (F.ε g) / 𝒯.d (r.φ (T.toCl g))) * algebraMap R _ (x g i k)) := rfl
  rw [MatRep.map_apply, Matrix.map_apply, this, map_mul, An.Two.Aux.tw_alg, An.Two.Aux.tw_of, mul_right_comm, ← map_mul, ← mul_assoc, ← Units.val_mul,
    ← (onePow R).map_mul, mul_div_cancel, mul_comm]; rfl

variable (R 𝒯) in
theorem local_tw : IsLocalHom (An.Two.Aux.tw R 𝒯.d) := .of_surjective _ (An.Two.Aux.tw_bij R 𝒯.d).2

theorem pos_mc {v : B.PrimesAboveP F.K} {j₀ r₀} {c : Half v × ι → Form v.K.fixingSubgroup ι A} (pos : IsPos t j₀ f r₀ c) (φ : Λ →+* 𝕀 R 𝒯.G) (_ : IsLocalHom φ)
    (a : A →+* An.Two 𝒯.E R) (_ : IsLocalHom (m.mc.comp a)) (e : ∀ y, a (f y) = An.Two.of _ _ (φ y)) (ej : ∀ y, φ (j₀ y) = algebraMap R⟦X⟧ _ (.C (j y)))
    (er : cpt (r.rep x) v = r₀.map φ) :
    IsPos t ((algebraMap R _).comp j) (inc R 𝒯.G) (cpt (universalTwist F.ε (r.φ.comp T.toCl).toMonoidHom x) v) fun i => ((c i).map a).map m.mc := by
  have := local_tw R 𝒯
  rw [← rep_tw, show cpt ((r.rep x).map (An.Two.Aux.tw R 𝒯.d)) v = r₀.map ((An.Two.Aux.tw R 𝒯.d).comp φ) from congrArg (MatRep.map · (An.Two.Aux.tw R 𝒯.d)) er,
    ← show ((An.Two.Aux.tw R 𝒯.d).comp φ).comp j₀ = (algebraMap R _).comp j from RingHom.ext fun y => by simp only [RingHom.comp_apply, ej, An.Two.Aux.tw_alg]; rfl,
    show (fun i => ((c i).map a).map m.mc) = fun i => (c i).map (m.mc.comp a) from funext fun _ => Finsupp.ext fun _ => rfl]
  exact pos.mapLocal _ _ (RingHom.ext fun y => (congrArg m.mc (e y)).trans (m.mc_of _))

theorem at_two {_ : DecidableEq (B.PrimesAboveP F.K)} (h : Small T x) {j : ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p u.K →+* R} {c : Half u × ι → _}
    (far : IsFarPos t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) 𝒯.E 𝒯.π (cpt x u) c) {χ : 𝒯.G →* Rˣ} (s : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R) {d : Conds B F ι (An.Two 𝒯.E R)}
    (hd : d = Function.update ((Companions₂.away t j x).map m.away) u fun i => (c i).map m.here) :
    At t (j.comp (CharacterCase.CharacterBoundary.unr u.K)) (x.twist (χ.comp (r.φ.comp T.toCl).toMonoidHom)) (r.rep x) (((evAt χ).comp m.mc).comp (An.Two.of _ _)) (d.map ((evAt χ).comp m.mc)) := by
  rw [← Det.conds_map]
  refine Spc.pull (at_twist_utw h _ s _ fun v => ?_) _ (local_tw R 𝒯) (rep_tw r) fun y => congrArg (evAt χ) (m.mc_of y)
  have alg {A : Type} [CommRing A] {a : A} (u : IsUnit (algebraMap A (Iwasawa A 𝒯.G) a)) : IsUnit a := by simpa using u.map (Iwasawa.aug A 𝒯.G)
  unfold Conds.map
  obtain rfl | ne := eq_or_ne v u
  · have := CohomologyPosition.EdgeBoundaryRing.isCompleteNoetherianLocal_boundaryRing R 𝒯.top
    rw [hd, Function.update_self]
    refine pos_mc r m far.isPos _ (Det.isLocal (p := p) (fun g => by rw [Iwasawa.mapCoeff_of]; exact Det.of_sub (p := p) g) fun a u => ?_) m.here
      ⟨fun a u => by_contra fun n => ?_⟩ m.here_of (fun _ => Iwasawa.mapCoeff_algebraMap ..) r.cpt_here
    · rw [Iwasawa.mapCoeff_algebraMap] at u; simpa using (alg u).map PowerSeries.constantCoeff
    · suffices (𝒯.E.I R).map (algebraMap _ (𝒯.E.𝔸 R)) ≤ (maximalIdeal _).comap (m.mc.comp m.here) from this ((CohomologyPosition.EdgeBoundaryRing.max_eq R 𝒯.top).le (x := a) n) u
      refine Ideal.map_le_iff_le_comap.2 fun y h => ?_
      rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.comp_apply, m.here_of, m.mc_of]
      exact An.Two.Aux.map_mc R 𝒯.ℓ_eq (Ideal.mem_map_of_mem ((inc R _).comp (An.Two.Aux.tw R 𝒯.d)) ((An.Two.Aux.map_I 𝒯.E R).le (Ideal.mem_map_of_mem _ h)))
  · rw [hd, Function.update_of_ne ne]
    exact pos_mc r m (Companions₂.isPos_away h v).2 (algebraMap R⟦X⟧ _) ⟨fun _ => alg⟩ m.away ⟨fun a u => alg (by rwa [← m.mc_away 𝒯.ℓ_eq])⟩ m.away_of (fun _ => rfl) (r.cpt_away ne)

end ArtinAllFields.EF.MC.GreenLemmaOverField.KuriharaRatioStationary
