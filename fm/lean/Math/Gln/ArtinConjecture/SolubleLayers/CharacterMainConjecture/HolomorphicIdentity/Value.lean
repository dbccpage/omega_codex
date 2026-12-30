import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.LocalMultivector
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.FlippedTypes
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Induced
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {χ ψ : Z.Twist K} {O R : Type} [CommRing O] [CommRing R] {fr : Frame (.flip F τ) K} {i : Fin fr.n} {z : P.Roots p} (G : Germ T F τ ψ O) {Δ : fr.Form T ℤ_[p]}
open Loc Matrix
open System (zpFinite)
open Wt0 (hm exists_root_of_hm_eq_zero)
local notation "ιC" => algebraMap ℂ_[p] (𝕌 p)

theorem val_chain {m : ℕ} (x : Fin m → fr.H i) (v : _ → R) (h) : Gal.val (chain x v) h = v ⬝ᵥ fun k => h (decAt B (fr.base i) (x k)) := by
  simp [chain, Gal.val, Fintype.linearCombination_apply, dotProduct]

theorem map_chain {m : ℕ} (x : Fin m → fr.H i) (v) {A : Type} [FunLike A O R] [AddMonoidHomClass A O R] (f : A) : (chain x v).mapRange f (map_zero f) = chain x (f ∘ v) := by
  classical
  ext; simp [chain, Fintype.linearCombination_apply, Finsupp.single_apply, apply_ite f]

theorem chain_mem {m : ℕ} (x : Fin m → fr.H i) (v : _ → R) : chain x v ∈ Finsupp.supported R R ((fr.place i).D ⊓ K.toSubgroup : Subgroup _) :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ (toLoc fr i (x k)).2)

theorem val_wedge (hT : IsLevel K T) (pt : IsPt T χ) (ne : ∀ i, ¬ IsEps χ fr i) (f : fr.IsForm Δ) {c d : fr.Vec (𝕌 p)}
    (hc : ∀ i, ∀ g ∈ (c i).support, g ∈ (fr.place i).D ⊓ K.toSubgroup) (hd : ∀ i, ∀ g ∈ (d i).support, g ∈ (fr.place i).D ⊓ K.toSubgroup)
    (off : ∀ j, fr.base j ≠ fr.base i → d j = c j) {a b} (H : ∀ h : Fib fr i → _, (∀ l, h l ∈ Z1 fr χ i) →
      a * (of fun j l : Fib fr i => Gal.val (c j) (emb ∘ h l ∘ Loc.inv fr i)).det = b * (of fun j l : Fib fr i => Gal.val (d j) (emb ∘ h l ∘ Loc.inv fr i)).det) :
    a * val Δ χ c = b * val Δ χ d := by
  have := zpFinite hT
  have g : Good fr.base (fun b => (b⁻¹ • B.place 1).D ⊓ K.toSubgroup) (fun i => {e | ∀ y ∈ Z1 fr χ i, Gal.val e (emb ∘ y ∘ Loc.inv fr i) = 0}) (ev T ℤ_[p] χ ∘ Δ) :=
    ⟨fun x m i e s z => val_family (ne i) (algebraMap ℤ_[p] _) (ev T ℤ_[p] χ).toRingHom emb (isRep_universalChar ℤ_[p] hT).p_mem
      (ev T ℤ_[p] χ).commutes (PointsOnArcs.spec ℤ_[p] pt hT).1 s z (fun g => Δ (Function.update x i g)) (f.cocycleInEachVariable x m i),
      fun x m i j n b => by simp only [Function.comp_apply, f.alt x m i j n b, map_neg]⟩
  obtain ⟨Λ, onto, ker⟩ := euler (ne i)
  choose h m hΛ using fun t => onto (Pi.single t 1)
  choose e he using fun t => (euler (ne i)).exists_chain (H := (fr.H i : Set (Γ p))) (.proj t ∘ₗ Λ) fun h z => congrFun ((ker h).1 z).2 t
  obtain ⟨W, hW⟩ := g.wedge (c := c) (fun _ _ _ => map_zero _) hc (fr.base i) (fun t => (e t).sum fun g a => .single (decAt B (fr.base i) g) (emb a))
    fun t => Submodule.sum_mem _ fun g _ => Finsupp.single_mem_supported _ _ (toLoc fr i g).2
  have key (d : fr.Vec (𝕌 p)) (s : ∀ i, ∀ g ∈ (d i).support, g ∈ (fr.place i).D ⊓ K.toSubgroup) (off) :=
    hW d (fun j t => Gal.val (d j) (emb ∘ h t ∘ Loc.inv fr i)) s off fun j y my => by
      obtain ⟨e1, e2, e3⟩ : Z1 fr χ j = Z1 fr χ i ∧ Loc.inv fr j = Loc.inv fr i ∧ fr.place j = fr.place i := by
        refine ⟨?_, congrArg (fun b => Function.invFun (decAt B b)) j.2, congrArg (·⁻¹ • B.place 1) j.2⟩
        unfold Z1 Frame.H Frame.loc; rw [j.2]
      rw [e1] at my
      have z := (ker (y - ∑ t, Λ y t • h t)).2 ⟨sub_mem my (sum_mem fun t _ => Submodule.smul_mem _ _ (m t)), by simp [hΛ, ← pi_eq_sum_univ']⟩
      have v (t) : Gal.val ((e t).sum fun g a => .single (decAt B (fr.base i) g) (emb a)) (emb ∘ y ∘ Loc.inv fr i) = emb (Λ y t) :=
        .trans (by rw [Gal.val_eq (e t)]; simp [Gal.val, Finsupp.sum]) (congrArg emb (he t y my))
      simp only [e2, Gal.val, map_sub, map_sum, map_smul, sub_eq_zero, smul_eq_mul] at v ⊢
      simp only [v]; simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
      refine .trans (Finset.sum_congr rfl fun g m => ?_) Finset.sum_comm
      obtain ⟨x, e⟩ := toLoc_surj fr i ⟨g, e3 ▸ s j g m⟩
      have : y x = _ := sub_eq_zero.1 (z x x.2)
      simp [show Loc.inv fr i g = x from (congrArg (Loc.inv fr i ·.1) e).symm.trans (inv_toLoc ..), this, Finset.mul_sum, mul_assoc, mul_comm (emb (Λ y _))]
  rw [val, val, key c hc fun _ _ => rfl, key d hd off, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [← mul_assoc, H _ fun _ => m _, mul_assoc]

theorem exists_sum_prod {I J : Type} [Fintype I] [Fintype J] (κ : Type) [Field κ] (a : I → R) (b : J → R) :
    ∃ e, ∀ φ : R →+* κ, φ e = (∑ i, φ (a i)) * ∏ j, φ (b j) := ⟨(∑ i, a i) * ∏ j, b j, by simp⟩

theorem exists_guard (hT : IsLevel K T) (pt : IsPt T ψ) {U} (hU : IsPrimeSet K U) : ∃ e : boundedHolomorphicSubalgebra₂ K T, atPt ψ e ≠ 0 ∧
    ∀ χ, IsPt T χ → atPt χ e ≠ 0 → OnBranch T ψ χ ∧ ∀ w ∈ U, TrivOn (up χ) w.D → TrivOn (up ψ) w.D := by
  classical
  have := zpFinite hT
  have := Fintype.ofFinite (CommGroup.torsion (Cl K.toSubgroup T))
  obtain ⟨n, v, hv, -⟩ := Gal.LineConditions.exists_reps_through hU (u := Empty.elim) (·.elim) (·.elim)
  choose s hs using show ∀ g, ∃ x, toCl K.toSubgroup T x = g from Quot.exists_rep
  choose E hE using show ∀ g (c : Qp p), ∃ e : boundedHolomorphicSubalgebra₂ K T, ∀ χ : Z.Twist K, atPt χ e = emb (c * (χ g).1) from fun g c =>
    ⟨⟨_, Subalgebra.smul_mem _ (apply_mem g) (emb c)⟩, fun _ => (map_mul emb _ _).symm⟩
  choose f f0 hf using show ∀ i, ∃ e : boundedHolomorphicSubalgebra₂ K T, atPt ψ e ≠ 0 ∧ ∀ χ, atPt χ e ≠ 0 → TrivOn (up χ) (v i).D → TrivOn (up ψ) (v i).D from fun i => by
    by_cases h : TrivOn (up ψ) (v i).D
    · exact ⟨1, one_ne_zero, fun _ _ _ => h⟩
    obtain ⟨g, m, n⟩ := not_forall₂.1 h
    refine ⟨⟨_, sub_mem (apply_mem g) (one_mem _)⟩, fun z => n (Units.ext (sub_eq_zero.1 z)), fun χ n h => (n (sub_eq_zero.2 (congrArg Units.val (h g m)))).elim⟩
  obtain ⟨e, he⟩ := exists_sum_prod (𝕌 p) (fun g : CommGroup.torsion (Cl K.toSubgroup T) => E (s g) (ψ (s g)).1⁻¹) f
  refine ⟨e, ?_, fun χ h ne => ?_⟩
  · rw [he]; exact mul_ne_zero (by simp only [hE]; simp) (Finset.prod_ne_zero_iff.2 fun i _ => f0 i)
  simp only [he, hE, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at ne
  refine ⟨⟨h, fun g fin => ?_⟩, fun w mw t => ?_⟩
  · obtain ⟨a, ha⟩ := PointsOnArcs.descend pt
    obtain ⟨b, hb⟩ := PointsOnArcs.descend h
    by_contra n
    have := sum_hom_units_eq_zero (G := CommGroup.torsion (Cl K.toSubgroup T)) ⟨⟨fun g => emb ((a g).1⁻¹ * (b g).1), by simp⟩, fun _ _ => by simp; ring⟩ fun e => n (by
      have := (map_eq_one_iff emb emb.injective).1 (DFunLike.congr_fun e ⟨_, fin⟩)
      rw [← ha, ← hb]; exact Units.ext ((inv_mul_eq_one₀ (Units.ne_zero _)).1 this).symm)
    simp only [← ha, ← hb, hs] at ne; exact ne.1 this
  have conj {χ : Z.Twist K} {w : Place p} (g : K.toSubgroup) (h : TrivOn (up χ) w.D) : TrivOn (up χ) (g.1 • w).D := fun x (m : x.1 • _ = _) => by
    simpa using h (g⁻¹ * x * g) (show (g.1⁻¹ * x.1 * g.1) • w = w by rw [mul_smul, mul_smul, m, inv_smul_smul])
  obtain ⟨i, g, m, rfl⟩ := hv.surj w mw
  exact conj ⟨g, m⟩ (hf i χ (ne.2 i (Finset.mem_univ _)) (inv_smul_smul g (v i) ▸ conj ⟨g⁻¹, inv_mem m⟩ t))

theorem exists_cover [IsNoetherianRing R] {Y : Type} (φ : Y → R →+* O) (x : Y → R) (h : ∀ y, φ y (x y) ≠ 0) : ∃ s : Finset Y, ∀ y, ∃ y' ∈ s, φ y (x y') ≠ 0 := by
  refine (CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ ((Submodule.fg_iff_compact _).1 (IsNoetherian.noetherian _)) (fun y => Ideal.span {x y}) le_rfl).imp fun s le y => ?_
  by_contra! z
  exact h y (iSup_le_iff.1 (le.trans (iSup₂_le fun a m => (Ideal.span_singleton_le_iff_mem (RingHom.ker (φ y))).2 (z a m))) y (Ideal.subset_span rfl))

theorem exists_monic_root_of_homogenization_eq_zero [Nontrivial R] {κ : Type} [Field κ] {μ : Polynomial R} (m : μ.Monic) (u : IsUnit (μ.coeff 0)) :
    ∃ π : Polynomial R, π.Monic ∧ ∀ (φ : R →+* κ) a b, hm φ μ a b = 0 → ∃ x, Root φ π x ∧ b = x * a := by
  obtain ⟨π, n, H⟩ := exists_root_unit κ m u
  refine ⟨_, n.mul (Polynomial.monic_X_sub_C 1), fun φ a b h => ?_⟩
  obtain rfl | z := eq_or_ne b 0
  · rw [hm, Finset.sum_range_succ, Finset.sum_eq_zero fun j l => by rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 l)), mul_zero]] at h
    simp [m.leadingCoeff] at h
    exact ⟨1, by simp [Root, h.1]⟩
  obtain ⟨r, rfl, k⟩ := exists_root_of_hm_eq_zero m z h
  exact ⟨_, (H k).inv.dvd (dvd_mul_right ..), (inv_mul_cancel_left₀ (H k).1 b).symm⟩

theorem CritPt.centre (fixed : IsFixedField K.toSubgroup) (h : B.wt ψ τ + B.wt ψ (Qb.conj * τ) = 1) (y : CritPt T ψ fr) : y.k τ + y.k (Qb.conj * τ) = 1 := by
  have self (g) : g ∈ F.embeddingsOver₂ g := by simp [Z.Flip.embeddingsOver₂]
  rw [← y.χ.2.2 _ (.inl (self _)), ← y.χ.2.2 _ (.inr (self _))] at h
  simp only [IsAlgPt.wt fixed ⟨_, _, y.seq⟩] at h; exact mod_cast h

variable (z Δ) in
def Matches (I : Set QPlace) (C : hyper T F τ ψ → fr.Vec (𝕌 p) → fr.Vec (𝕌 p)) (α : O) : Prop :=
  ∃ e₁ ∈ mult T F τ ψ, ∃ e₂ ∈ mult T F τ ψ, ∃ (u : AddChar (GQ → ℤ) (𝕌 p)) (μ : Polynomial (boundedHolomorphicSubalgebra₂ K T)), μ.Monic ∧ ∀ (y : CritPt T ψ fr) c v, fr.IsStar z y.χ c →
    Ultra.HasLim (y.value I) v → ∃ x, Root (atPt y.χ.1) μ x ∧ e₁ y.χ * val Δ y.χ (C y.χ fun j => ιC (y.fac j) • c j) = u y.k * x * e₂ y.χ * G.val y.χ α * v

theorem matches_star (ind : F.Induces τ) (data : Crit.Data fr z) (rich : ∃ g : K.toSubgroup, eps p g = 1 ∧ ¬ IsOfFinOrder (ψ g)) (centre : B.wt ψ τ + B.wt ψ (Qb.conj * τ) = 1)
    (xi : fr.IsXi Δ) : Matches z G Δ (Typ.flip F τ).conn (fun _ c => c) 1 := by
  have := zpFinite G.level
  obtain ⟨g, g1, g2⟩ := rich
  obtain ⟨W, _, _, _, _, _, _, _, fr', u, u', T₀, T₀', I, I', onto, avoid⟩ := data T ψ g G.level G.self.1 g1 g2
  obtain ⟨Δ', xi', vΔ⟩ := Crit.isXi_base W I.good I.le G.level xi
  obtain ⟨e, e0, he⟩ := exists_guard G.level G.self.1 I.zeta.level.1
  replace he (y : {y : CritPt T ψ fr // atPt y.χ.1 e ≠ 0}) := he _ y.1.χ.2.1 y.2
  have H (y : {y : CritPt T ψ fr // atPt y.χ.1 e ≠ 0}) : Crit.CritEq T fr z y.1.χ W u := by
    choose b mb hb using fun i => not_forall₂.1 (y.1.bk.ne_eps i)
    choose a ha using show ∀ i, ∃ a : fr.H i, fr.loc y.1.χ i a ≠ 1 from fun i => by
      by_contra! h
      obtain ⟨s, m⟩ := (lists fr i I.good I.le).2.ne
      exact one_pos.not_ge (((y.1.crit _).2 m).trans_eq (y.1.wt G.fixed (n := 0)
        ((P.wt_of_finOrder (isOpen_H fr i) fun g m => h ⟨g, m⟩ ▸ .one).trans Int.cast_zero.symm)))
    exact Crit.critEq I I' ⟨I.zeta.level, Crit.etale_nonempty ind I.zeta.level, onto⟩ (fun w m => mt ((he y).2 w m.1) (avoid w m))
      (a := fun i => Tate.toK (toLoc fr i (a i))) (b := fun i => Tate.toK (toLoc fr i ⟨b i, mb i⟩)) (fun i => ⟨(toLoc fr i _).2.1, (toLoc fr i _).2.1⟩)
      (fun i => ⟨(loc_eq ..).symm.trans_ne (ha i), fun h => hb i ((loc_eq fr _ i ⟨b i, mb i⟩).trans (Units.ext (.trans (emb.injective h) (eps_eq (i := i) _))))⟩) G.level y.1.χ.2.1
  choose μ x m un x0 H using fun y => H y Δ' xi'
  choose π mπ hπ using fun y => exists_monic_root_of_homogenization_eq_zero (κ := 𝕌 p) (m y) (un y)
  obtain ⟨s, hs⟩ := exists_cover (fun y : {y : CritPt T ψ fr // atPt y.χ.1 e ≠ 0} => (ev T W y.1.χ.1).toRingHom) x x0
  have u0 : ιC (u 0) ≠ 0 := (map_ne_zero _).2 fun z => by simpa [z] using I.zeta.unit.norm 0
  obtain ⟨U, hU⟩ : ∃ U : AddChar (GQ → ℤ) (𝕌 p), ∀ k, U k = ιC (u k) / ιC (u 0) := ⟨⟨fun k => ιC (u k) / ιC (u 0), div_self u0, fun k l => by
    rw [div_mul_div_comm, ← map_mul, ← I.zeta.unit.add, map_mul, mul_div_mul_right _ _ u0]⟩, fun _ => rfl⟩
  obtain ⟨μ₁, mon, one⟩ := exists_one (Iwasawa W (Cl K.toSubgroup T)) (𝕌 p)
  have me : (fun χ => atPt χ.1 e) ∈ mult T F τ ψ := ⟨⟨_, bounded_le_nice (fun _ => And.left) e.2⟩, e0, fun _ => rfl⟩
  refine ⟨_, me, _, mul_mem me (const_mem u0), U, _, ((Polynomial.monic_prod_of_monic s π fun y _ => mπ y).mul mon).map (toBoundedFunctions G.level), fun y c v star lim => ?_⟩
  by_cases z0 : atPt y.χ.1 e = 0
  · exact ⟨1, root_map.2 ((one _).dvd (dvd_mul_left ..)), by simp [z0]⟩
  obtain ⟨y', ms, ne⟩ := hs ⟨y, z0⟩
  obtain ⟨al, lv⟩ := MixedFunctionalEquation.of_algSeq y.seq y.χ.2.1
  obtain ⟨r, root, h⟩ := hπ y' _ _ _ (H y' y.χ y.k c v ⟨y.χ.2.1, fun g f => ((he ⟨y, z0⟩).1.eq g f).trans ((he y').1.eq g f).symm⟩ y.crit
    (by rw [← mul_one Qb.conj, AlgebraicSequences₂.wt_conj al.alg.exists.choose_spec 1 τ, y.centre G.fixed centre]; exact one_ne_zero) star
    { y.bk with mem := star.mem, kill := fun i h m => by rw [Frame.sub, if_pos (place_above.2 (Set.mem_univ _))] at m; rw [star.val i h m.1, m.2 z _ ((lists fr i I.good I.le).2.off ⟨i, rfl⟩), map_zero] }
    ⟨_, al, lv, lim.congr ((MixedFunctionalEquation.sq_eq y.seq.level).mono fun m e => by rw [e]; rfl)⟩ ne)
  refine ⟨r, root_map.2 (root.dvd ((Finset.dvd_prod_of_mem _ ms).mul_right _)), ?_⟩
  have f0 : ιC (∏ j, y.fac j) ≠ 0 := (map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  change _ = r * (ιC (u y.k / ∏ j, y.fac j) * v) at h
  obtain ⟨f, hf, -⟩ := Gal.exists_multilinear (ev T ℤ_[p] y.χ.1 ∘ Δ)
  rw [vΔ _ _ y.χ.2.1, val, hf, map_div₀] at h
  rw [val, hf, f.map_smul_univ, h, hU, map_one, ← map_prod, smul_eq_mul, Pi.mul_apply]; field_simp

open Zeta.Flip.Join in
theorem matches_rows (fl : Zeta.Flip.IsFlip (Typ.flip F τ) false) (hK : (Typ.flip F τ).Over K) (form : fr.IsForm Δ) (H : Matches z G Δ (Typ.flip F τ).conn (fun _ c => c) 1)
    (C : fr.Vec O) (α : MixedPrime fr → O) (rows : ∀ v, ∃ (i : _) (D : Pres T fr i) (c β : _), ix fr i = v ∧ IsRows z G D c (α v) β ∧ ∀ j : Fib fr i, C j = IwasawaFunctions₂.chain D.x (c (some j))) :
    Matches z G Δ (B.P false) (fun χ _ j => (C j).mapRange (G.val χ) (map_zero _)) (∏ v, α v) := by
  have le : fixedGrp K ≤ (Typ.flip F τ).k.toSubgroup := fun g m => by simpa using hK _ m
  have fin := (isMod (B := B) (le.trans F.le_E) false)
  obtain ⟨I, hI⟩ : ∃ I : Finset (MixedPrime fr) → Set QPlace, ∀ s w, w ∈ I s ↔ w ∈ B.P false ∨ ∃ v ∉ s, w ∈ Z.primeOf (fixedGrp K) (B.inducedPlace v.g) := ⟨fun _ => {w | _}, fun _ _ => .rfl⟩
  suffices ∀ s, Matches z G Δ (I s) (fun χ c j => if ix fr j ∈ s then (C j).mapRange (G.val χ) (map_zero _) else c j) (∏ v ∈ s, α v) by
    simpa [show I .univ = B.P false by ext; simp [hI]] using this .univ
  refine Finset.induction ?_ fun v s nm ⟨e₁, m₁, e₂, m₂, u, μ, mon, H⟩ => ?_
  · simpa [show I ∅ = (Typ.flip F τ).conn by rw [← conn_eq fl, ← (frame_spec (star := false) (fr := fr) G.fixed (good fl) le).2.1]; ext; simp [hI]] using H
  obtain ⟨i, D, r, β, rfl, R, hC⟩ := rows v
  obtain ⟨f₁, n₁, f₂, n₂, u', μ', mon', H'⟩ := R.eq
  obtain ⟨π, mπ, hπ⟩ := exists_root_mul (𝕌 p) mon mon'
  refine ⟨_, mul_mem m₁ n₁, _, mul_mem m₂ n₂, u * u', π, mπ, fun y c v star lim => ?_⟩
  obtain ⟨γ, δ, root', ⟨γ0, gam⟩, det⟩ := H' y
  have ch (s w) (m : w ∈ I s) : w.char = p := ((hI s w).1 m).elim (fin.4 ·) fun ⟨v, _, g, m, e⟩ => e ▸ fin.1.stable g m _ (B.char_inducedPlace _)
  obtain ⟨x, root, h⟩ := H y c _ star (((Ultra.HasLim.const γ).mul lim).congr (gam.mono fun m h => by
    rw [← h _ ⟨?_, (Set.finite_singleton p).subset (Set.image_subset_iff.2 (ch _))⟩ (ch _) ((hI ..).trans (or_iff_left fun ⟨v, n, m⟩ =>
      n (Finset.mem_insert.2 (.inl (MixedPrime.inj G.fixed v (ix fr i) m)))))]
    · congr 1; ext w; simp only [Set.mem_union, hI, Finset.mem_insert, or_assoc]
      exact or_congr_right ⟨(·.elim (fun ⟨v, n, m⟩ => ⟨v, n ∘ .inr, m⟩) (⟨ix fr i, nm, ·⟩)), fun ⟨v, n, m⟩ =>
        (em' (v = ix fr i)).imp (fun k => ⟨v, not_or.2 ⟨k, n⟩, m⟩) (by rintro rfl; exact m)⟩
    · simp only [hI]; exact fun g m w => Or.imp (fin.2.stable g m w) fun ⟨v, n, a, k, e⟩ => ⟨v, n, g * a, mul_mem m k, by rw [mul_smul, e]⟩))
  have su (s : Finset (MixedPrime fr)) (j g) (m : g ∈ (if ix fr j ∈ s then (C j).mapRange (G.val y.χ) (map_zero _) else ιC (y.fac j) • c j).support) : g ∈ (fr.place j).D ⊓ K.toSubgroup := by
    split_ifs at m
    swap; exact star.mem j g (Finsupp.support_smul m)
    obtain ⟨i, D, r, -, e, -, hC⟩ := rows (ix fr j)
    replace e : fr.base j = fr.base i := congrArg Subtype.val e.symm
    rw [hC ⟨j, e⟩] at m; rw [Frame.place, e]; exact chain_mem _ _ (Finsupp.support_mapRange m)
  have W := val_wedge (i := i) (a := f₁ y.χ * ιC γ) (b := u' y.k * δ * f₂ y.χ * G.val y.χ (α (ix fr i))) G.level y.χ.2.1 y.bk.ne_eps form (su (insert (ix fr i) s)) (su s)
    (fun j n => by simp [show ix fr j ≠ ix fr i from fun e => n (congrArg Subtype.val e)]) fun h m => by
      have e (j : Fib fr i) : ix fr j = ix fr i := Subtype.ext j.2
      simp only [e, Finset.mem_insert_self, nm, if_true, if_false, hC, map_chain, val_chain, Function.comp_apply, inv_dec]
      rw [det h m, CritPt.star, RingHom.map_det]
      refine congrArg _ (congrArg Matrix.det (ext fun j l => ?_))
      have := star.val j (h l ∘ Loc.inv fr i)
      unfold Frame.H Frame.loc at this; rw [j.2, inv_comp] at this
      exact (map_mul ιC _ _).trans ((congrArg _ (this (m l)).symm).trans (map_smul (Finsupp.linearCombination (𝕌 p) (emb ∘ h l ∘ Loc.inv fr i)) _ _).symm)
  refine ⟨_, hπ root root', mul_left_cancel₀ ((map_ne_zero ιC).2 γ0) ?_⟩
  simp only [Finset.prod_insert nm, map_mul, Pi.mul_apply, AddChar.mul_apply]
  linear_combination e₁ y.χ * W + u' y.k * δ * f₂ y.χ * G.val y.χ (α (ix fr i)) * h

end ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
