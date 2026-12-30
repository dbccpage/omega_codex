import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Disc
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Cyclic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Split
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Selmer
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Removal
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt IsLocPt)
open scoped PowerSeries
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (O : Type) {A R C : Type} [CommRing O] [CommRing A] [IsCNL A] [CommRing R] [IsCNL R] [CommRing C] [IsCNL C]
  (X : Set (Place p)) (S : F.Lev) (Q : GPt F n A⟦X⟧)

def IsConst (ψ : A →+* C) (χ : Fin (n + 1) → F.G → Cˣ) : Prop := ∃ S₁ ≥ S, S₁.IsDeep ∧ ∀ T ≥ S₁,
  ∀ (Λ D : Type) [CommRing Λ] [IsCNL Λ] [Algebra O Λ] [CommRing D] [IsCNL D] [Algebra O D] [IsLocalHom (algebraMap O D)] (U : GPt F n Λ) (f : C →+* D) [IsLocalHom f]
    (z : Λ →ₐ[O] D⟦X⟧), IsUniv O (.std F X) T U → Along U Q (f.comp ψ) z → ∃ z₀ : Λ →ₐ[O] D, IsLocalHom z₀ ∧ U.map z₀ = diagPt (.std F X) (fun k g => f (χ k g)) ∧
      ∀ r, ((pointData U).hom O).toRingHom.IsIntegralElem r → z r = .C (z₀ r)

variable {X S Q} {P : Rep p n A} {𝔞 : Ideal A} {e i : ℕ}

theorem psum_C (k) (a : R) : psum (k + 1) (.C a) = a := by simp [psum, Finset.sum_range_succ']

theorem rep_map {N} (h : IsRep E F.G N P) (f : A →+* R) [IsLocalHom f] : (P.map f).rep F = (P.rep F).map f := MonoidHom.ext fun g => by
  rw [(h.map f).rep_apply, MatRep.map_apply, h.rep_apply, Gal.map_toMat]; rfl

theorem diagPt_map (b : Gal.Frame F) (χ : Fin (n + 1) → F.G → R) (f : R →+* C) : (diagPt b χ).map f = diagPt b fun k g => f (χ k g) := by
  ext <;> simp [diagPt, Gal.Frame.o, Gal.El.map, apply_ite f]

theorem Diag.terms {x : MatRep F.G (Fin (n + 1)) C} {χ} (d : Diag x χ) (fx : IsFixedField F.G) (i s) (a : ofSeq p s ∈ F.G) (b : ∀ m, ofAbsGaloisRat p (s m) ∈ F.G) :
    ∀ᶠ m in NatHyperfilter, χ i ⟨_, b m⟩ = χ i ⟨_, a⟩ := by
  obtain ⟨V, o, h⟩ := CentralEmbeddingProblem.exists_open (S := wildLev F) fx (fun _ h => ⟨p, h⟩) (χ i) (d.const i) (d.unr i)
  filter_upwards [((tendsto_ultralimit s).const_mul (ulim s)⁻¹).eventually_mem (o.mem_nhds (by simp))] with m k
  exact (χ i).eq_iff.2 (h ((ofSeq p s)⁻¹ * ofAbsGaloisRat p (s m)) (by simpa [toAbsGaloisRat_ofSeq] using k)).snd

variable [IsScal p O] (rep : IsRep E F.G (pPlaces p) P) (base : F.IsBase (n + 1) X) (d : IsDisc P 𝔞 X S Q) (op : maximalIdeal A ^ e ≤ 𝔞)
include rep base d op

theorem exists_chars {α} (hα : α ∈ (wildLev F).homs (ZMod (p ^ i))) (triv : ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → α g = 0) (dies : ∀ g, α g = 0 → P.IsOneMod 𝔞 g)
    {s} (hs : α = 0 ∨ α s = 1) (ψ : A →+* C) [IsLocalHom ψ] (ker : ∀ a ∈ 𝔞, ψ a = 0) (pm : (p : C) ∈ maximalIdeal C) {l : Fin (n + 1) → C}
    (roots : ((P.map ψ).rep F s).charpoly = ∏ k, (.X - .C (l k))) (one : ∀ k, l k - 1 ∈ maximalIdeal C) (dvd : ∏ k, (Polynomial.X - Polynomial.C (l k)) ∣ Polynomial.X ^ p ^ i - 1) :
    ∃ χ, Diag ((P.map ψ).rep F) χ ∧ IsConst O X S Q ψ (χ ·) := by
  have pow (k) : l k ^ p ^ i = 1 := by
    simpa [sub_eq_zero] using Polynomial.dvd_iff_isRoot.1 ((Finset.dvd_prod_of_mem (fun k => Polynomial.X - Polynomial.C (l k)) (Finset.mem_univ k)).trans dvd)
  let χ (k) : F.G →* Cˣ := MonoidHom.toHomUnits ⟨⟨fun g => l k ^ (α g).val, by simp [show α 1 = 0 from (CentralEmbeddingProblem.toHom hα).map_one]⟩, fun a b => by
    dsimp only; rw [hα.1, ZMod.val_add, ← pow_eq_pow_mod _ (pow k), pow_add]⟩
  have χ1 (k) {g} (h : α g = 0) : χ k g = 1 := Units.ext (by simp [χ, h])
  have y1 {g} (h : α g = 0) : (P.map ψ).x g = 1 := .trans (Matrix.ext fun a b => (RingHom.sub_mem_ker_iff ψ).1 (ker _ (dies g h a b))) (Matrix.map_one ψ ψ.map_zero ψ.map_one)
  have x1 {g} (h : α g = 0) : (P.map ψ).rep F g = 1 := by rw [(rep.map ψ).rep_apply, y1 h, Gal.toMat_one]
  refine ⟨χ, ⟨fun k g h => χ1 k (hα.2 g h), fun k => .desc _ Units.val ((CentralEmbeddingProblem.homs_const hα).comp (l k ^ ·.val)) Units.val_injective, fun k g h => χ1 k (CentralEmbeddingProblem.homs_unr hα h),
    fun k g => Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one _ _) (one k), fun w a g b => ⟨x1 (triv w a g b), fun k => χ1 k (triv w a g b)⟩, fun g => ?_⟩, ?_⟩
  · refine .trans (congrArg _ ?_) (charpoly_pow roots (α g).val)
    rw [← map_pow, MonoidHom.eq_iff]
    exact x1 ((CentralEmbeddingProblem.toHom hα).eq_iff.1 (show α g = α _ by rw [CentralEmbeddingProblem.homs_pow hα]; obtain h | h := hs <;> simp [h]))
  obtain ⟨S₁, le, dp, H⟩ := cyclic_eq O hα triv base d.deep (hs.imp_right fun h a => ⟨s ^ a.val, by simp [CentralEmbeddingProblem.homs_pow hα, h]⟩)
  refine ⟨S₁, le, dp, fun T le Λ D _ _ _ _ _ _ _ U f _ z u al => ?_⟩
  obtain ⟨z₀, ⟨l₀, e₀⟩, -⟩ := u.lift D _ (isLocPt_diag hα triv (l := f ∘ l) (by simpa using map_nonunit f _ pm) (fun k => by simpa using map_nonunit f _ (one k))
    fun k => by simpa using congrArg f (pow k))
  have lC : IsLocalHom (PowerSeries.C (R := D)) := ⟨fun a h => by simpa using h.map PowerSeries.constantCoeff⟩
  have zero {x : A⟦X⟧} (h : ∀ l, x.coeff l ∈ 𝔞) : x.map (f.comp ψ) = 0 := by ext l; simp [ker _ (h l)]
  have ey (g) : ((U.map z).x g).y = ((P.map ψ).x g).map (PowerSeries.C.comp f) := al.eq ▸ Matrix.ext fun a b =>
    ((RingHom.sub_mem_ker_iff _).1 (zero (d.x g a b))).trans (PowerSeries.map_C ..)
  have et : (U.map z).t = PowerSeries.C.comp f ∘ (P.map ψ).t := funext fun j => by rw [al.eq]; simp [d.t]
  refine ⟨z₀, l₀, e₀.trans (by simp [χ]), H T le Λ D⟦X⟧ U z (.comp ⟨PowerSeries.C, fun _ => PowerSeries.algebraMap_apply.symm⟩ z₀) s (fun k => .C (f (l k))) u al.loc ⟨fun a h => l₀.1 _ (lC.1 _ h)⟩
    (al.eq ▸ d.pt.map _) (al.eq ▸ funext₂ fun v k => zero fun j => ?_) (fun g h => by rw [ey, y1 h]; simp) hs ?_ (fun k => by simpa using map_nonunit (PowerSeries.C.comp f) _ (one k))
    (by simpa [Polynomial.map_prod] using Polynomial.map_dvd (PowerSeries.C.comp f) dvd) ((congrArg (·.map PowerSeries.C) e₀).trans (by simp [diagPt_map]))⟩
  · by_cases w : Wild v
    · simp [d.pt.η_zero v fun h => h.1.1 ⟨p, w⟩]
    cases j
    exacts [(Submodule.sub_mem_iff_left _ (zero_mem _)).1 (disc_const d op (.η ⟨v, w⟩ k)), d.const (.η ⟨v, w⟩ k) _]
  · rw [GPt.mat, ey, et, ← Gal.map_toMat, ← (rep.map ψ).rep_apply, Matrix.charpoly_map, roots]; simp [Polynomial.map_prod]

theorem exists_diag (ne : 𝔞 ≠ ⊤) (cy : Cyclic P 𝔞 i F) (big : (n + 1) * e + e ≤ i) (φ : A →+* R) [IsLocalHom φ] (ker : ∀ a ∈ 𝔞, φ a = 0) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (f : R →+* C) (s : C →+ R), IsLocalHom f ∧ f.Finite ∧ (p : C) ^ e = 0 ∧ s 1 = 1 ∧ (∀ a x, s (f a * x) = a * s x) ∧
      ∃ χ, Diag ((P.map (f.comp φ)).rep F) χ ∧ IsConst O X S Q (f.comp φ) (χ ·) := by
  obtain ⟨α, hα, onto, triv, dies⟩ := cy
  obtain ⟨g, hg⟩ : ∃ g, α = 0 ∨ α g = 1 := onto.elim (⟨1, .inl ·⟩) fun h => (h 1).imp fun _ => .inr
  have dvd := charpoly_dvd (J := (maximalIdeal A).map φ) (e := e) (M := (P.rep F g).map φ) (by rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]; exact op.trans ker) fun a b => by
    rw [← Matrix.map_one φ φ.map_zero φ.map_one, ← Matrix.map_sub φ φ.map_sub]
    refine Ideal.mem_map_of_mem φ ?_
    rw [rep.rep_apply, ← Gal.toMat_one P.t, Matrix.sub_apply, Gal.toMat_apply, Gal.toMat_apply, ← mul_sub]; exact Ideal.mul_mem_left _ _ (rep.x_mem g g.2 a b)
  obtain ⟨C, _, _, f, s, l, fin, s1, lin, roots⟩ := exists_roots (k := n + 1) (Matrix.charpoly_monic _) (by simp) dvd
  have := isCNL_of_finite_of_isLocalRing f fin
  have lo := fin.to_isIntegral.isLocalHom (Function.LeftInverse.injective (g := s) fun a => by simpa [s1] using lin a 1)
  have nil : (p : C) ^ e = 0 := by
    simpa using congrArg f (ker _ (op (Ideal.pow_mem_pow (I := maximalIdeal A) (x := (p : A)) (fun h => d.pt.p_mem (by simpa using h.map PowerSeries.C)) e)))
  replace dvd : ∏ k, (Polynomial.X - Polynomial.C (l k)) ∣ (Polynomial.X - 1) ^ ((n + 1) * e) := by simpa [roots] using Polynomial.map_dvd f dvd
  refine ⟨C, _, this, f, s, lo, fin, nil, s1, lin, exists_chars O rep base d op hα triv dies hg _ (fun a h => by simp [ker a h]) (IsNilpotent.not_isUnit ⟨e, nil⟩) (l := l) ?_
    (fun k => IsNilpotent.not_isUnit ⟨(n + 1) * e, ?_⟩) (dvd_pow_sub_one Fact.out nil dvd big)⟩
  · rw [← roots, ← Matrix.charpoly_map, rep_map rep]; rfl
  · simpa using Polynomial.dvd_iff_isRoot.1 ((Finset.dvd_prod_of_mem (fun k => Polynomial.X - Polynomial.C (l k)) (Finset.mem_univ k)).trans dvd)

end ArtinAllFields.EF.MC.TupleFiniteness
