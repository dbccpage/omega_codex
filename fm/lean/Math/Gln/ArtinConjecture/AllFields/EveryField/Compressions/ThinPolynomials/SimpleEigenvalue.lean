import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.FormExtension
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.SimpleEigenvalue.Main
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.SimpleEigenvalue.Finiteness
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}

namespace SimpleEigenvalueOperator
variable {R : Type} [CommRing R] [IsLocalRing R] {y : 𝕋 (OO W) D.K n →+* R} {val : X.Ops n S → R} {𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)}

theorem words_gen (r : Reads X b y val) (H : Subring (X.polys n S)) (l : words X n S ≤ H)
    (sc : ∀ (f : X.polys n S) (t), (∀ a c : X.polys n S, val (a * f * c).1 = y t * val (a * c).1) → f ∈ H) (f) : f ∈ H := by
  obtain ⟨e, -, o⟩ := r.on_
  refine closure_mem H (fun T h => ?_) f
  obtain h | h | ⟨t, h⟩ := h
  · exact l (Subring.subset_closure (.inl h))
  · exact l (Subring.subset_closure (.inr h))
  · exact sc T _ fun a c => ThetaCoefficients.val_smul o.has t fun i => show a.1 i * T.1 i * c.1 i = t i • (a.1 i * c.1 i) by
      rw [show T.1 i = t i • 1 from congrFun h i, mul_smul_one, smul_mul_assoc]

variable (L : IsHighLevel X n b S)
include L

theorem hUnit_of_un_residue (c : IsComp X.𝔱 n b S (X.Z n S) y val) (e : (maximalIdeal R).comap y = RankInduction₂.hecke (X.Y n b S)) {𝔥} {g : HeckePolynomial₂ X n S}
    (h : IsUnitAtPrime ((residue R).comp y) 𝔥 (residue R (lin X val (mp y g)))) : IsHeckeThetaUnit X b 𝔥 g := by
  have := L.line.prime
  obtain ⟨ι, hι⟩ := ParallelLoci.RegularCompressions.exists_gen (ParallelLoci.RegularCompressions.ker_res e)
  have o := c.ord
  rw [← hι] at o
  rw [← lin_mp, mp_mp, ← hι, L.line.unique ι o, ← mp_mp, lin_mp] at h
  obtain ⟨u, i, a, j, E⟩ := h
  exact ⟨u, i, a, j, ι.injective ((ι.map_mul _ _).trans E)⟩

theorem simple_of (s : Site X b S 𝔭) (γ : X.Gen n b m S) {f Δ} (nv : ¬ Van ((residue γ.R).comp γ.x) (overK 𝔭) Δ)
    (h : Disc (γ.x.comp (plainDataHom (OO W) D n).toRingHom) (fun T : X.polys n S => γ.val T.1) f Δ) : Simple X b m 𝔭 f := by
  obtain ⟨r, e, -⟩ := L.gen γ
  have := γ.comp.pt.art
  have ke := ParallelLoci.RegularCompressions.ker_res γ.pt
  have reg := s.reg
  rw [← ke] at reg
  refine ⟨?_, fun 𝔯 q l l' rg => ?_⟩
  · obtain ⟨Q, sl, u, i, a, j, E⟩ := h.exists_isRankOneElement_single (r.isCoef L) reg nv
    exact ⟨Q, (isThin_iff L s.reg.le).2 ⟨(unitAt_iff L r γ.pt).2 ⟨u, i, a, j, Ideal.Quotient.eq.1 E⟩, fun γ' => (slim_of_faithful_generic_compression L r γ.pt γ.ker sl le_rfl γ').1⟩⟩
  · rw [← ParallelLoci.RegularCompressions.ker_res e] at rg
    obtain ⟨Q, sl, un⟩ := h.exists_under (r.isCoef L) reg nv q (ke.le.trans l) l' rg
    refine ⟨Q, hUnit_of_un_residue L γ.comp e un, fun γ' => ?_⟩
    rw [← mp_mp] at sl ⊢
    exact (slim_of_faithful_generic_compression L r γ.pt γ.ker sl le_rfl γ').1

theorem exists_disc (r : Reads X b y val) (e : (maximalIdeal R).comap y = RankInduction₂.hecke (X.Y n b S)) (k : RingHom.ker y = fam X n b m S) {U : Type} [CommRing U]
    {x : U →+* R} (ra : ∀ t, ∃ a, x a = y t) {𝔮 : Ideal U} (q : 𝔮.IsPrime) (ke : RingHom.ker ((residue R).comp x) ≤ 𝔮) (ch : ∀ s : ℕ, (s : U) ∈ 𝔮 → s = 0)
    {F} (sl : IsRankOneElement (lin X val) (mp x F)) {u} (mu : u ∉ 𝔮) (un : residue R (lin X val (mp x F)) = residue R (x u)) :
    ∃ f ∈ words X n S, ∀ g : X.polys n S, ∀ᶠ s : ℕ in atTop, ∃ Δ, ¬ Van ((residue R).comp x) 𝔮 Δ ∧ Disc y (fun T : X.polys n S => val T.1) (f + s • g) Δ := by
  have := L.family.noeth m
  obtain ⟨Λ, _, _, _, y, φ, _, inj, rfl, e₀, k₀, su, hw, nil⟩ := exists_sub L.family.toIsRibbon e k
  obtain ⟨z, uz, cz⟩ := L.pure_gen.cuts L
  obtain ⟨v, Q, r₀, pr⟩ := exists_true L (e ▸ r.reg) uz cz e₀ k₀
  obtain ⟨j, α, hα⟩ := r₀.finite L
  obtain ⟨_, int⟩ := finite_of (v := fun T : X.polys n S => v T.1) (y := y) (fun i a c => α i a.1 c.1) (fam X n b m S) k₀
    fun f => (hα f.1).imp fun _ h a c => h a.1 c.1
  have c := r₀.isCoef L
  obtain ⟨d, ρ, h⟩ := exists_rest (v := ev fun T : X.polys n S => v T.1) hw nil c (slim_of_apply_mul_mul c.one pr)
  obtain ⟨k₁, k₂⟩ := r₀.akin L φ r
  obtain ⟨_, -, ho⟩ := r₀.on_
  have c' := r.isCoef L
  have o : lin X (φ ∘ v) 1 = 1 := by rw [← (mp φ).map_one, lin_mp, c.one, φ.map_one]
  obtain ⟨f, mf, H⟩ := h.exists_word φ c su int (baer hw nil) inj (k₁.isCoef c' o) (fun a c => (ThetaCoefficients.valAdd ho.has).map_add a.1 c.1) (words_gen r₀) ra q ke ch
    (k₁.isRankOneElement_and_form_eq c' o sl).1 ⟨u, mu, (k₁.res c' o _).trans un⟩
  exact ⟨f, mf, fun g => (H g).mono fun _ ⟨Δ, n, h⟩ => ⟨Δ, n, h.akin (k₁.isCoef c' o) k₂ c'.one⟩⟩

theorem exists_line (pos : 0 < m) (s : Site X b S 𝔭) : ∃ f ∈ words X n S, ∀ g : X.polys n S, ∀ᶠ k : ℕ in atTop, Simple X b m 𝔭 (f + k • g) := by
  obtain ⟨𝔮, N, (li : 𝔮.comap (plainToLadder (OO W) D n).toRingHom = overK 𝔭), -, ap⟩ := s.calm
  obtain ⟨R, _, _, x, val, e, k, c, -⟩ := L.pure m pos
  have := c.pt.art
  obtain ⟨j, hj⟩ := exists_pow e
  obtain ⟨F, u, mu, su, H⟩ := ap j
  obtain ⟨un, th⟩ := H R x val e hj c
  obtain ⟨F, eF, sl⟩ := exists_poly x val su th
  rw [← eF] at un
  replace un : residue R (lin X val (mp x F)) = residue R (x u) := Ideal.Quotient.eq.2 un
  have ke := (ParallelLoci.RegularCompressions.ker_res e).le.trans N.ge
  rw [← show (plainToLadder (OO W) D n).toRingHom.comp (plainDataHom (OO W) D n).toRingHom = (RankInduction₂.data (OO W) D.K n).toRingHom from RingHom.ext plainToLadder_dataP, ← RingHom.comp_assoc] at c
  let γ : X.Gen n b m S := ⟨R, x.comp (plainToLadder (OO W) D n).toRingHom, val, by rw [← Ideal.comap_comap, e]; rfl, by rw [← RingHom.comap_ker, k, (L.ribbonData.2 m).2.1]; rfl, c⟩
  obtain ⟨r, e', k'⟩ := L.gen γ
  obtain ⟨f, mf, H⟩ := exists_disc L r e' k' (x := x) (fun t => ⟨(plainToLadder (OO W) D n).toRingHom ((plainDataHom (OO W) D n).toRingHom t), rfl⟩) N.prime ke
    (nat_mem (p := p) N.prime (Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem)) fun h => s.char (nat_comap.1 (li.le (nat_comap.2 h))))
    (sl ((residue_ne_zero_iff_isUnit _).1 (un.trans_ne fun z => mu (ke z)))) mu un
  exact ⟨f, mf, fun g => (H g).mono fun _ ⟨Δ, nv, h⟩ => simple_of L s γ (fun v => nv (Van.map (f := (plainToLadder (OO W) D n).toRingHom) (by rw [li]; exact v))) h⟩

end SimpleEigenvalueOperator

theorem exists_simple {b' 𝔭} (L : IsHighLevel X n b S) (L' : IsHighLevel X n b' S) (pos : 0 < m) (s : Site X b S 𝔭) (s' : Site X b' S 𝔭) :
    ∃ f ∈ words X n S, Simple X b m 𝔭 f ∧ Simple X b' m 𝔭 f := SimpleEigenvalueOperator.exists_both (SimpleEigenvalueOperator.exists_line L pos s) (SimpleEigenvalueOperator.exists_line L' pos s')

end ArtinAllFields.EF.Rat.ThinPolynomials
