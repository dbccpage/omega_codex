import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionFarTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.IdentityTheorem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.BoundaryCoordinates
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {Λ A : Type} [CommRing Λ] [IsCNL Λ] [CommRing A] [IsCNL A]

namespace CohomologyPosition.RankOnePosition

theorem two_card (t) : 2 * (cmType K t).card = Module.finrank ℚ_[p] K := by
  classical
  obtain ⟨w, hw⟩ := deg_surjective (p := p) 1
  have le (t) : (cmType K t).card ≤ (cmType K !t).card := Finset.card_le_card_of_injOn (gal w).toAlgHom.comp (fun σ h => by
    obtain ⟨v, hv⟩ := exists_weil_emb σ
    have := side_eq (σ := (gal w).toAlgHom.comp σ) (w := w * v) fun x => by rw [map_mul]; exact congrArg (gal w) (hv x)
    simpa [cmType, this, side_eq hv, hw] using h) fun σ _ τ _ h => AlgHom.ext fun x => (gal w).injective (AlgHom.congr_fun h x)
  have e := (cmType K t).card_add_card_compl
  rw [show (cmType K t)ᶜ = cmType K !t by ext; simp [cmType, Bool.eq_not_iff], AlgHom.card] at e
  have a := le t; have b := le !t; rw [Bool.not_not] at b; omega

section
variable {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ}

theorem atEdge_comp {A' : Type} [CommRing A'] (h : AtEdge f r) (a : A →+* A') [IsLocalHom a] : AtEdge (a.comp f) r := by
  cases h; constructor <;> (try simp only [← map_natCast a p, RingHom.comp_apply, map_mem_nonunits_iff a, isUnit_map_iff a]) <;> assumption

variable {c : X → Form K.fixingSubgroup ι A} (cyc : ∀ i v, (c i).val (fun g => (r g).map f *ᵥ v - v) = 0) (z : Y → contCocycles Λ r.lin ∅) (m : X → Y → A)
  (dual : ∀ σ τ, ∑ l, m τ l * (c σ).on f r (z l) = if σ = τ then 1 else 0)
include cyc dual

theorem isCond_of_dual : IsCond f r c := by
  have e := Matrix.detRowAlternating.toMultilinearMap.map_sum fun τ l => m τ l • fun σ => (c σ).on f r (z l)
  have one : Matrix.det (.of fun τ => ∑ l, m τ l • fun σ => (c σ).on f r (z l)) = 1 := by
    rw [← Matrix.det_one (n := X)]; congr 1; ext; simp [dual, Matrix.one_apply, eq_comm]
  obtain ⟨s, -, u⟩ := exists_of_isUnit_sum (one.symm.trans e ▸ isUnit_one)
  rw [MultilinearMap.map_smul_univ] at u
  exact ⟨cyc, z ∘ s, by rw [← Matrix.det_transpose]; exact isUnit_of_mul_isUnit_right u⟩

theorem isPos_of_dual (hp : p ≠ 2) (h : AtEdge f r) (e : Fintype.card X = Module.finrank ℚ_[p] K * Fintype.card ι) {t j} {s : Finset X} {d : s → _}
    (k : IsPos t j f r d) (kill : ∀ i, ∀ τ ∉ s, ∑ l, m τ l * (d i).on f r (z l) = 0) : IsPos t j f r fun σ : s => c σ := by
  obtain ⟨a, ha⟩ : ∃ a : Matrix s s A, Matrix.of (fun i => (d i).on f r) = a * Matrix.of fun σ : s => (c σ).on f r := by
    choose a ha using fun i => (isCond_of_dual cyc z m dual).spanned hp j h e (k.cycle i)
    refine ⟨.of fun i σ => a i σ, Matrix.ext fun i y => ?_⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, ha, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at kill ⊢
    refine ((s.sum_coe_sort fun σ => a i σ * (c σ).on f r y).trans (Finset.sum_subset s.subset_univ fun τ _ n => mul_eq_zero_of_left ?_ _)).symm
    rw [← kill i τ n]; simp only [Finset.mul_sum, mul_left_comm (m _ _)]
    rw [Finset.sum_comm]; simp [← Finset.mul_sum, dual]
  obtain ⟨y, u⟩ := k.indep
  rw [show (Matrix.of fun i k => (d i).on f r (y k)) = a * .of fun (σ : s) k => (c σ).on f r (y k) from congrArg (·.submatrix id y) ha, Matrix.det_mul] at u
  refine ⟨isCond_of_dual (fun σ : s => cyc σ) z (m ·) (by simp [dual]), k.card, fun σ => (k.isForm_iff hp h).2 ⟨a⁻¹ σ, funext fun y => ?_⟩⟩
  have := (a.nonsing_inv_mul_cancel_left (Matrix.of fun σ : s => (c σ).on f r) (isUnit_of_mul_isUnit_left u)).symm
  rw [← ha] at this
  simpa [Matrix.mul_apply] using congrFun₂ this σ y

end

open Filter in
theorem kill {G X : Type} [Fintype X] [DecidableEq X] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p Λ] (hp : p ≠ 2) {Fr : Frame K} {D : Bd Fr}
    {j : Unr p →+* Λ} {E : Edge p G} {π : K.fixingSubgroup →ₜ* G} (l : IsLocal E (onUnits π)) (H : CharacterCase.Halves D E π j)
    {F : Type} [NormedField F] [NormedAlgebra ℂ_[p] F] [CompleteSpace F] [IsUltrametricDist F] {ι : Λ →+* F} (pt : IsPoint ι)
    (inj : Function.Injective ι) (hj : ∀ a, ι (j a) = algebraMap ℂ_[p] F (a : PadicAlgCl p)) {t} {d : X → _}
    (k : IsFarPos t j E.top π (1 : MatRep K.fixingSubgroup Unit Λ) d) (i) {τ} (hτ : τ ∈ cmType K t) :
    ∑ q ∈ (d i).support ×ˢ .univ, d i q.1 * (Edge.map E.isHom_top (.id Λ) (H.m τ q.2) * algebraMap _ _ (H.z q.2 q.1.1)) = 0 := by
  let _ := NormedAlgebra.restrictScalars (PadicAlgCl p) ℂ_[p] F
  obtain ⟨ζ⟩ : Nonempty (Roots p ℂ_[p]) := inferInstance
  have o₁ (l) := Edge.isOver_map (.id Λ) E.isHom_top (H.over_m τ l)
  have o₂ (l g) := Bdry.isOver_algebraMap (I := E.top.I Λ) (T := E.top.T Λ) (H.z l g)
  have o (q) (_ : q ∈ (d i).support ×ˢ (.univ : Finset (Fin H.n))) := (k.isOver i q.1).mul ((o₁ q.2).mul (o₂ q.2 q.1.1))
  have v (q) (_ : q ∈ (d i).support ×ˢ (.univ : Finset (Fin H.n))) := (E.top.val_mul (C := ℂ_[p]) pt (k.isOver i q.1) ((o₁ q.2).mul (o₂ q.2 q.1.1))).and
    ((E.top.val_mul pt (o₁ q.2) (o₂ q.2 q.1.1)).and (E.val_map pt E.isHom_top (.id Λ) (H.over_m τ q.2)))
  refine E.top.eq_zero pt ζ inj ((Bdry.dagger _ _).sum_mem o) 1 fun ξ _ => Nat.frequently_even.mp ?_
  rw [one_mul]
  filter_upwards [(E.top.tendsto_θ_mul ζ ξ).eventually ((E.top.val_sum pt _ o).and ((E.top.val_algebraMap pt).and ((eventually_all_finset _).2 v))), (k.far ℂ_[p] F ζ ι pt (RingHom.ext hj)).at ξ,
    (l.level (R := F) hp ζ 1 (by simp [tOf]) D.c).at ξ,
    (E.tendsto_θ_mul ζ ξ).eventually ((E.tendsto_map (algebraMap ℂ_[p] F) (norm_algebraMap' F)).eventually (H.val F ι pt hj))] with n v far lev val even
  simp only [Edge.top_θ] at v far ⊢
  generalize E.θ ζ n * ξ = χ at v far lev val ⊢
  obtain ⟨n, rfl⟩ := even.two_dvd
  let δ := (Chars.map (algebraMap ℂ_[p] F) (norm_algebraMap' F) χ).comp (onUnits π)
  have hδ (u) : (δ u : F) = (χ (onUnits π u) : ℂ_[p]) • 1 := Algebra.algebraMap_eq_smul_one _
  replace lev := lev even δ fun u _ => hδ u
  have mem := ((D.span_far lev.1 lev.2).2 t).le (Submodule.subset_span ⟨τ, hτ, (val δ (fun _ => rfl) τ).symm⟩)
  have e (x) : E.val ι x (Chars.map (algebraMap ℂ_[p] F) (norm_algebraMap' F) χ) = E.val ι x χ := E.val_chars_map _ _ (fun _ => rfl) ..
  have e' (x) : ArtinSoluble.L.ev ι x (Chars.map (algebraMap ℂ_[p] F) (norm_algebraMap' F) χ) = ArtinSoluble.L.ev ι x χ := by simp [ArtinSoluble.L.ev, Algebra.smul_def]
  simp only [e, e'] at mem
  refine Eq.trans ?_ (congrFun ((((far even).2 (ofChar δ) fun w => by ext; simp [hδ, onUnits_recip]).2 _ ⟨continuous_pi fun _ => continuous_finsetSum _ fun l _ =>
    continuous_const.mul ?_, fun g h => ?_⟩).1 mem) i)
  · simp only [v.1, Finsupp.sum, Finset.mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨a, b, c⟩ := v.2.2 q hq
    rw [a, b, c, v.2.1]; rfl
  · exact CharacterCase.continuous_of_isCont (pt.isPoint_evHom χ) ((H.memCocycleFam l).cont.map (.proj ()))
  · have z (l) : H.z l (g * h) = H.z l g + Iwasawa.of Λ (π g) * H.z l h := by simpa [CharacterCase.locUniv, MatRep.ofChar, Matrix.mulVec] using congrFun ((H.memCocycleFam l).mul g h) ()
    rw [Matrix.smul_mulVec, MonoidHom.one_apply, Matrix.map_one _ ι.map_zero ι.map_one, Matrix.one_mulVec]; ext
    simp [z, pt.ev_add (p := p), pt.ev_mul (p := p), ev_of (p := p), mul_add, Finset.sum_add_distrib, Algebra.smul_def, Finset.mul_sum, mul_left_comm]

end CohomologyPosition.RankOnePosition

open Classical in
theorem isPos_halves {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p Λ] (hp : p ≠ 2) {Fr : Frame K} {D : Bd Fr}
    {j : Unr p →+* Λ} {E : Edge p G} {π : K.fixingSubgroup →ₜ* G} (l : IsLocal E (onUnits π)) (H : CharacterCase.Halves D E π j)
    {F : Type} [NormedField F] [NormedAlgebra ℂ_[p] F] [CompleteSpace F] [IsUltrametricDist F] {ι : Λ →+* F} (pt : IsPoint ι)
    (inj : Function.Injective ι) (hj : ∀ a, ι (j a) = algebraMap ℂ_[p] F (a : PadicAlgCl p)) (a : E.𝔸 Λ →+* A)
    (ha : ∀ x ∈ Bdry.ideal _ _, a x ∈ maximalIdeal A) (hG : ∀ g, E.ℓ g = 1 → a (algebraMap _ _ (Iwasawa.of Λ g)) - 1 ∈ maximalIdeal A) (t) :
    IsPos t ((algebraMap Λ (Iwasawa Λ G)).comp j) (a.comp (algebraMap _ _)) (CharacterCase.locUniv Λ π)
      fun σ : cmType K !t => Form.map a ((H.c σ).mapDomain (·, ())) := by
  have : IsCNL (Iwasawa Λ G) := {}
  have := E.top.isLocalRing (Λ := Λ) rfl
  have max : maximalIdeal (E.top.𝔸 Λ) = E.top.𝕀 Λ := Ideal.ext fun x => (E.top.isUnit_iff rfl).not_left
  have : IsAdicComplete (maximalIdeal (E.top.𝔸 Λ)) (E.top.𝔸 Λ) := by rw [max]; infer_instance
  have : IsCNL (E.top.𝔸 Λ) := {}
  obtain ⟨d, k⟩ := exists_farPos (cmType K !t) t j E.top π (1 : MatRep K.fixingSubgroup Unit Λ) hp rfl (l.imp fun _ h u hu => ⟨trivial, (h u hu).2⟩)
    (fun i k => .const ((1 : Matrix Unit Unit Λ) i k)) (by simp) (by simp [CohomologyPosition.RankOnePosition.two_card])
  have le : (E.top.I Λ).map (a.comp (algebraMap _ _)) ≤ maximalIdeal A :=
    Ideal.map_le_iff_le_comap.2 (E.top.I_le (fun x hx => ha _ (Ideal.mem_map_of_mem _ (E.algebraMap_mem_I hx))) fun g _ h => by simpa only [Ideal.mem_comap, map_sub, map_one, RingHom.comp_apply] using hG g h)
  obtain ⟨b, hb⟩ := Bdry.exists_lift (T := E.top.T Λ) _ _ le (not_not.1 fun n => by
    have := Ideal.map_le_iff_le_comap.1 le
    refine (show E.T Λ ∈ (maximalIdeal A).comap (a.comp (algebraMap _ _)) from ?_) ((Bdry.isUnit_T (E.I Λ) (E.T Λ)).map a)
    obtain ⟨n, x, h⟩ := k.edge.curve _ (Bdry.isUnit_T _ _) (E.T Λ) (show _ ∈ maximalIdeal _ by rw [Iwasawa.maximalIdeal_eq]; exact Iwasawa.of_sub_one_mem_adicIdeal _ _)
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance n ((Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right x _ (by assumption))).1 (this (Bdry.algebraMap_mem_ideal.1 (max.le h)))))
  have eb : b.comp (algebraMap (Iwasawa Λ G) _) = a.comp (algebraMap _ _) := RingHom.ext hb
  have : IsLocalHom b := ⟨fun x => not_imp_not.1 fun n => le (by rw [← eb, ← Ideal.map_map]; exact Ideal.mem_map_of_mem b (max.le n))⟩
  have ab : ∀ x, b (Edge.map E.isHom_top (.id Λ) x) = a x := RingHom.congr_fun (Bdry.hom_ext (maximalIdeal A) (F := a) (F' := b.comp (Edge.map E.isHom_top (.id Λ)))
    (fun x hx => ha _ (Ideal.mem_map_of_mem _ hx)) fun x => by simp [hb]).symm
  have edge := eb ▸ CohomologyPosition.RankOnePosition.atEdge_comp k.edge b
  have pos : IsPos t ((algebraMap Λ (Iwasawa Λ G)).comp j) (a.comp (algebraMap _ _)) (locTw π (1 : MatRep K.fixingSubgroup Unit Λ)) fun i => (d i).map b := k.isPos.map hp k.edge (.id _) b eb edge
  rw [show locTw π (1 : MatRep K.fixingSubgroup Unit Λ) = CharacterCase.locUniv Λ π from MonoidHom.ext fun _ => Matrix.ext fun _ _ => by simp [locTw, CharacterCase.locUniv]] at pos edge
  have val (σ z) : (Form.map a ((H.c σ).mapDomain (·, ()))).val z = ∑ g ∈ (H.c σ).support, a (H.c σ g) * z g () := by
    rw [Form.val, Form.map, Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapDomain_index_inj (Prod.mk_left_injective _)]; rfl
  refine CohomologyPosition.RankOnePosition.isPos_of_dual (c := fun σ => Form.map a ((H.c σ).mapDomain (·, ()))) (fun σ v => ?_) (fun l => ⟨_, H.memCocycleFam l⟩) (fun τ l => a (H.m τ l)) (fun σ τ => ?_) hp edge (by simp) pos fun i τ n => ?_
  · rw [val]; refine Finset.sum_eq_zero fun g hg => ?_
    have : π g = 1 := Abelianization.commutator_subset_ker π.toMonoidHom (H.comm σ g hg)
    simp [Matrix.mulVec, CharacterCase.locUniv, this]
  · simpa [Form.on, val, Finsupp.linearCombination_apply, Finsupp.sum] using congrArg a (H.dual σ τ)
  · have := congrArg b (CohomologyPosition.RankOnePosition.kill hp l H pt inj hj k i (τ := τ) (by simpa [cmType] using n))
    simp only [Finset.sum_product_right, map_sum, map_mul, map_zero, ab, hb] at this
    refine (Finset.sum_congr rfl fun l _ => ?_).trans this
    rw [Form.on, Form.val, Form.map, Finsupp.sum_mapRange_index (by simp), Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end ArtinAllFields.EF.MC
