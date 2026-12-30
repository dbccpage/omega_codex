import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Density.AnnihilatingForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Density.Subtorus
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CharacterDensity
open C C.Mix Filter Function
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W]
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))} {χ : Z.Twist K} {k : GQ → ℤ} {v : P.V} {𝒢 σ : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]

theorem ev_eq [IsFiniteZpModule p (Cl K.toSubgroup T)] (hT : IsLevel K T) (θ : Rec.Char p (Cl K.toSubgroup T)) : Mix.ev T W (θ.comp (toCl _ T)) = atPt W θ :=
  ((SpreadingBranches.isPt_comp hT θ).eq_ev hT _ fun _ => atPt_of W θ _).symm

theorem crit_mul (hK : Ground B K) (hT : IsLevel K T) {θ : Rec.Char p (Cl K.toSubgroup T)} (h : Crit B T t (θ.comp (toCl _ T)) k)
    (q : Cl K.toSubgroup T →ₜ* 𝒢) {ξ : Rec.Char p 𝒢} (fin : IsOfFinOrder ξ) : Crit B T t ((θ * ξ.comp q).comp (toCl _ T)) k :=
  h.mul hK hT (SpreadingBranches.isPt_comp hT (ξ.comp q)) (PointsOnArcs.fin_iff.2 ((PointsOnArcs.fin_iff.1 fin).imp fun _ h => ⟨h.1, fun _ => h.2 _⟩))

theorem exists_basis (hK : Ground B K) (hT : IsLevel K T) (hd : P.IsDets d) (h : Crit B T t χ k) (A : Rec.Ab (P.F v) 𝒢) :
    ∃ (φ : 𝒢 →ₜ* Cl K.toSubgroup T) (m : _) (g : Option (Fin (P.a v) ⊕ Fin (P.a v)) → P.G v) (b : Option (Fin (P.a v) ⊕ Fin (P.a v)) → _),
      (∀ g, φ (A.gal g) = toCl _ T (P.loc v g)) ∧ Mix.ev T W χ m ≠ 0 ∧ (∀ l, IsUniversalCharCocycle A (b l)) ∧ ∀ y : P.G v → Iwasawa W (Cl K.toSubgroup T),
      (fun g _ => y g) ∈ (MatRep.ofChar ((universalChar W K.toSubgroup T).comp (P.loc v).toMonoidHom)).cocycleFam (Iwasawa W (Cl K.toSubgroup T)) ∅
        (Iwasawa W (Cl K.toSubgroup T)) → ∀ x, ∑ l, DetMap.hom W φ (b l x) * y (g l) = m * y x := by
  have := System.zpFinite hT
  obtain ⟨φ, hφ⟩ := A.gal_univ _ ((toCl _ T).comp (P.loc v))
  replace hφ : ∀ g, φ (A.gal g) = toCl _ T (P.loc v g) := DFunLike.congr_fun hφ
  obtain ⟨ψ, -, e, -⟩ := h.exists_local hK v A
  obtain ⟨d₀, h₀⟩ := exists_isDet₀ A (CriticalPoints.finrank P v)
  obtain ⟨u, eu⟩ := DetMap.dets_eq hT hd A hφ h₀
  obtain ⟨g, ne⟩ : ∃ g, at₀ ψ (d₀ g) ≠ 0 := by
    have c : Fin (P.a v) → Rec.IsCocycle (P.F v) (A.toGal ψ) 0 := fun _ => ⟨by simp, continuousOn_const⟩
    obtain ⟨w, hw, un⟩ := existsUnique_wedge h₀ (CriticalPoints.finrank P v) (CriticalPoints.reg hK h A e) c c
    by_contra! n
    simpa using un (w + 1) fun g => (hw g).trans (by simp [n])
  refine ⟨φ, DetMap.hom W φ (d₀ g), g, fun l x => d₀ (update g l x), hφ, by rwa [DetMap.ev_hom hT A hφ h.1 e, map_ne_zero], (cramer h₀ g).1,
    fun y hy x => u.isUnit.mul_left_cancel ?_⟩
  simpa only [eu, mul_assoc, Finset.mul_sum] using (cramer (hd v) g).2 y hy x

def value (F : σ → P.Form W T) (Φ : MvPolynomial σ (Iwasawa W (Cl K.toSubgroup T))) (χ : Z.Twist K) (c : ∀ v, Chains P v) : 𝕌 p :=
  Φ.eval₂ (Mix.ev T W χ).toRingHom fun j => Gal.app (Mix.ev T W χ ∘ F j) (P.glue (toCond Mix.emb c))

theorem poly_mem {X Λ U ι : Type} [CommRing Λ] [CommRing U] [Fintype ι] [DecidableEq ι] {L : ι → Type} [∀ i, Fintype (L i)] (R : Subring (X → U))
    (f : X → Λ →+* U) (hf : ∀ a, (f · a) ∈ R) (y : ∀ i, L i → X → U) (hy : ∀ i l, y i l ∈ R) (F : σ → (∀ i, L i) → Λ) (Φ : MvPolynomial σ Λ) :
    (fun x => Φ.eval₂ (f x) fun j => ∑ l : ∀ i, L i, (∏ i, y i (l i) x) * f x (F j l)) ∈ R := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simpa using hf a
  | add _ _ a b => simp only [MvPolynomial.eval₂_add]; exact R.add_mem a b
  | mul_X _ j a =>
    convert R.mul_mem a (R.sum_mem (t := .univ) fun l _ => R.mul_mem (R.prod_mem (t := .univ) fun i _ => hy i ((l : ∀ i, L i) i)) (hf (F j l))) using 1
    ext; simp

variable (hK : Ground B K) (wT : Wide (halfSystemType B t) K T) (hd : P.IsDets d) {F : σ → P.Form W T} (hF : ∀ j, P.IsForm (F j))
  {Φ : MvPolynomial σ (Iwasawa W (Cl K.toSubgroup T))} {n : ℕ} (hΦ : Φ.IsHomogeneous n)
include hK wT hd hF hΦ

theorem step (h : Crit B T t χ k) (c : ∀ v, Chains P v)
    (van : ∀ ψ (b : Chains P v), Crit B T t ψ k → (∀ w ≠ v, BlochKatoMultivector.loc P ψ w = BlochKatoMultivector.loc P χ w) → Kills z t ψ k b → value F Φ ψ (update c v b) = 0) : value F Φ χ c = 0 := by
  have hT := wT.level
  have := System.zpFinite hT
  choose 𝒢 _i _j _k A using fun v => Rec.exists_ab _ B.odd (CriticalPoints.exists_root P hK v)
  replace A := fun v => (A v).some
  choose φ m g b hφ m0 co cr using fun v => exists_basis hK hT hd h (A v)
  have key : ∀ χ c, (∏ i : P.EmbeddingIndex, Mix.ev T W χ (m i.1)) ^ n * value F Φ χ c = Φ.eval₂ (Mix.ev T W χ).toRingHom fun j =>
      ∑ l : ∀ i : P.EmbeddingIndex, Option (Fin (P.a i.1) ⊕ Fin (P.a i.1)), (∏ i : P.EmbeddingIndex, Gal.val (toCond Mix.emb c i.1 i.2) fun x => Mix.ev T W χ (DetMap.hom W (φ i.1) (b i.1 (l i) x))) *
        Mix.ev T W χ (F j (P.tup fun i => g i.1 (l i))) := fun χ c => by
    refine (homog hΦ ..).symm.trans (congrArg (Φ.eval₂ _) (funext fun j => expand (X := fun i : P.EmbeddingIndex => P.G i.1) (Mix.ev T W χ ∘ F j) (fun i s => B.dec (P.g i.1) s.1) _
      (fun i l x => Mix.ev T W χ (DetMap.hom W (φ i.1) (b i.1 l x))) (fun i => g i.1) (fun x i => ?_) fun i => toCond Mix.emb c i.1 i.2))
    have := congrArg (Mix.ev T W χ) (cr i.1 _ ((hF j).memCocyclesUpdate x i) (x i))
    simp only [map_sum, map_mul, update_eq_self] at this; exact this
  obtain ⟨θ, rfl⟩ : ∃ θ : Rec.Char p (Cl K.toSubgroup T), θ.comp (toCl _ T) = χ := (PointsOnArcs.descend h.1).imp fun _ e => ContinuousMonoidHom.ext e
  have lc : ∀ (θ : Rec.Char p (Cl K.toSubgroup T)) w g, θ.comp (φ w) ((A w).gal g) = θ.comp (toCl _ T) (P.loc w g) := fun θ w g => congrArg θ (hφ w g)
  obtain ⟨ψ, l, e, wts, hl⟩ := h.exists_local hK v (A v)
  obtain rfl : ψ = θ.comp (φ v) := ContinuousMonoidHom.ext ((A v).gal_surj.forall.2 fun g => by rw [e, lc])
  obtain ⟨N, q, inj, tr⟩ := exists_torus wT (A v)
  have := spread (W := W) (A v) (φ v) B.seven_le (P.list v) z t q ((A v).gal_surj.forall.2 fun g o => inj g (hφ v g ▸ o)) θ wts
    (fun i => ((hl t i).2.2 rfl).trans (hl t i).1.ge)
    (f := fun x => (∏ i : P.EmbeddingIndex, Mix.ev T W (x.1.comp (toCl _ T)) (m i.1)) ^ n * value F Φ (x.1.comp (toCl _ T)) (update c v x.2)) ?_
    (fun ξ fin x c' ex kill => mul_eq_zero_of_right _ (van _ c' (crit_mul hK hT h q fin) (fun w ne => ?_) ⟨x, fun i => ?_, kill⟩)) (c v)
  · simp only [update_eq_self] at this
    exact (mul_eq_zero_iff_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => m0 _))).1 this
  · have gen : ∀ {f}, Gen W (A v) (P.a v) (φ v) f → f ∈ Subring.closure {f | Gen W (A v) (P.a v) (φ v) f} := fun h => Subring.subset_closure h
    generalize Subring.closure {f | Gen W (A v) (P.a v) (φ v) f} = R at gen
    have ms : ∀ y, (fun x => Mix.ev T W (x.1.comp (toCl _ T)) y) ∈ R := fun y => by simp only [ev_eq hT]; exact gen (.meas y)
    simp only [key]
    refine poly_mem R (fun x => (Mix.ev T W (x.1.comp (toCl _ T))).toRingHom) ms (fun (i : P.EmbeddingIndex) l x =>
      Gal.val (toCond Mix.emb (update c v x.2) i.1 i.2) fun y => Mix.ev T W (x.1.comp (toCl _ T)) (DetMap.hom W (φ i.1) (b i.1 l y))) (fun ⟨w, i⟩ l => ?_) _ Φ
    obtain rfl | ne := eq_or_ne v w
    · simp only [val_cond, update_self, fun θ => DetMap.ev_hom (W := W) hT (A v) (hφ v) (SpreadingBranches.isPt_comp hT θ) (lc θ v)]
      simpa only [Gal.val_eq, map_sum, map_mul] using gen (.form i _ (co v l))
    · simp only [val_cond, update_of_ne ne.symm]
      rw [← Finset.sum_fn]; exact R.sum_mem fun g _ => R.mul_mem (gen (.const _)) (ms _)
  · refine funext fun s => Units.ext (congrFun ((toGal_eq (A w) fun g => ?_).symm.trans (toGal_eq (A w) (lc θ w))) s)
    simp [hφ, tr w ne]
  · rw [← toGal_eq (A v) (lc _ v), ← (hl t i).1]; exact ex i

theorem all (van : ∀ χ c, Crit B T t χ k → (∀ v, Kills z t χ k ((c : ∀ v, Chains P v) v)) → value F Φ χ c = 0) (h : Crit B T t χ k) (c) : value F Φ χ c = 0 := by
  suffices ∀ (s : Finset P.V) χ (c : ∀ v, Chains P v), Crit B T t χ k → (∀ v ∉ s, Kills z t χ k (c v)) → value F Φ χ c = 0 from this .univ χ c h (by simp)
  refine Finset.induction (fun χ c h k => van χ c h (by simpa using k)) fun v s _ ih χ c h kill =>
    step (z := z) (v := v) hK wT hd hF hΦ h c fun ψ b h e kb => ih _ _ h fun w m => ?_
  obtain rfl | ne := eq_or_ne w v
  · rwa [update_self]
  · rw [update_of_ne ne, Kills, e w ne]; exact kill w (by simp [m, ne])

theorem dense (h : P.Van z t d F Φ) (c : P.Cond ℤ) (hc : ∀ v i, ∀ g ∈ (c v i).support, g ∈ commutator (P.G v)) :
    Φ.eval (fun j => Gal.app (F j) fun i => (P.glue c i).mapRange Int.cast Int.cast_zero) = 0 := by
  have hT := wT.level
  have := System.zpFinite hT
  obtain ⟨r, hr, van⟩ := h
  obtain ⟨s, hs, nb⟩ := eventually_all.2 (BlochKatoMultivector.general P t W ((half B t).indicator 1) hK hT)
  obtain ⟨χ, h⟩ := exists_crit t hK hT
  obtain ⟨θ, rfl⟩ : ∃ θ : Rec.Char p (Cl K.toSubgroup T), θ.comp (toCl _ T) = χ := (PointsOnArcs.descend h.1).imp fun _ e => ContinuousMonoidHom.ext e
  have : ∀ v i, ∃ b : commutator (P.G v) →₀ ℤ, b.mapDomain Subtype.val = c v i := fun v i =>
    ⟨_, Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun g m => ⟨⟨g, hc v i g m⟩, rfl⟩⟩
  choose b hb using this
  refine (mul_left_mem_nonZeroDivisors_eq_zero_iff (mul_mem hr hs)).1 (eq_zero θ fun ξ fin => .trans ?_
    (all (z := z) (χ := (θ * ξ).comp (toCl _ T)) hK wT hd hF (hΦ.C_mul (r * s)) (fun χ c h kill => ?_) (crit_mul hK hT h (.id _) fin)
      fun v i => (b v i).mapRange Int.cast Int.cast_zero)) <;> rw [value, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  · rw [ev_eq hT, map_mul]
    generalize atPt W (θ * ξ) = f
    refine congrArg (f (r * s) * ·) ((MvPolynomial.eval₂_comp f.toRingHom _ Φ).trans (congrArg (Φ.eval₂ _) (funext fun j =>
      (Gal.map_app f.toRingHom _).trans (congrArg (Gal.app _) (funext fun i => ?_)))))
    simp only [Places.glue, toCond, ← hb, Finsupp.mapRange_mapRange, comp_def, map_intCast,
      Finsupp.mapDomain_mapRange _ _ (Int.cast : ℤ → 𝕌 p) Int.cast_zero Int.cast_add]
  refine mul_eq_zero_of_ne_zero_imp_eq_zero fun ne => ?_
  rw [map_mul, mul_ne_zero_iff] at ne
  obtain ⟨e, x, he, q⟩ := base hK hT hd h (fun v => nb χ h.1 ne.2 v h) kill
  simp only [q _ (hF _)]
  rw [homog hΦ, van χ e h he ne.1, mul_zero]

end ArtinSoluble.L.CharacterCase.CharacterDensity
