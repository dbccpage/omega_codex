import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Value
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.ConjugatePlaceForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.CyclotomicPoints
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.CyclotomicDirection
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Epsilon
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {ψ : Z.Twist K} {O ι : Type} [CommRing O] [Fintype ι] [DecidableEq ι] {Q : ι → Marked p} {fr : Frame (.flip F τ) K} {z : P.Roots p}
open Loc Matrix
open System (zpFinite)
open Zeta.Flip.Join (MixedPrime ix frameIndex_surjective)

theorem ofChar_apply {G R : Type} [Group G] [CommRing R] (χ : G →* Rˣ) (g) : MatRep.ofChar χ g () () = χ g := mul_one (χ g).1

theorem above_conn {w} (h : w ∈ above p t.conn) : w ∈ pPlaces p := by
  obtain ⟨v, m, g, -, rfl⟩ := h
  obtain ⟨x, -, rfl⟩ := (B.placesOf_eq _).le m
  exact (isLevel_pPlaces ⊤).stable _ trivial _ (B.place_mem x)

theorem restrict_mem {h} (m : h ∈ (MatRep.ofChar ψ.toMonoidHom).cocycles ℤ_[p] T) (i) : (fun s => h (inK _ (decAt B (fr.base i) s)) ()) ∈ Z1 fr ψ i := by
  rw [← res_mem, show res fr i _ = Tate.loc (fr.place i) h from funext ((toLoc_surj fr i).forall.2 fun s => funext fun _ =>
    (res_apply ..).trans (congrArg (h · ()) (inK_of_mem _)))]
  exact Tate.loc_mem m _

theorem exists_numbers (G : Germ (S ∪ primes K Q) F τ ψ O) (ind : F.Induces τ) (ht : (Typ.flip F τ).Good) (hK : (Typ.flip F τ).Over K) (hS : IsLevel K S)
    (strict : ∀ w ∈ etale (.flip F τ) S, ∃ g : K.toSubgroup, ↑g ∈ w.D ∧ ψ g ≠ 1)
    (pt : IsPt S ψ) (new : IsNew K S Q) (one : ∀ i, ψ (inK _ (Q i).φ) = 1) {g : K.toSubgroup} (g1 : eps p g = 1) (g2 : ψ g ≠ 1)
    {V : Type} [Fintype V] [DecidableEq V] {r : V → Fin fr.n} [DecidablePred fun v => IsEps ψ fr (r v)]
    (inj : ∀ v w, fr.base (r v) = fr.base (r w) → v = w) (onto : ∀ j, ∃ v, fr.base j = fr.base (r v)) {D : ∀ i, Pres (S ∪ primes K Q) fr i}
    (rel : ∀ i, Gal.CyclotomicPoints.IsRel (.ofChar (universalChar ℤ_[p] K.toSubgroup (S ∪ primes K Q))) (chain (D i).x (D i).r))
    {c : ∀ i, Option (Fib fr i) → Fin ((fr.H i).index + 2) → O} {α β : Fin fr.n → O}
    (R : ∀ i, IsRows z G (D i) (c i) (α i) (β i)) {C : fr.Vec O} (hC : ∀ v (j : Fib fr (r v)), C j = chain (D (r v)).x (c (r v) (some j))) :
    ∃ (Δ : fr.Form (S ∪ primes K Q) ℤ_[p]) (e : O) (N : Finset ι → O), fr.IsXi Δ ∧ G.x e ≠ 0 ∧
      IsNum (.ofChar ψ.toMonoidHom) (rankOneFlipCocycles S (S ∪ primes K Q) fr ψ) Q 1 (fun J => emb (G.x (N J))) ∧ ∀ χ, G.val χ (∏ v : {v // IsEps ψ fr (r v)}, α (r v)) *
        Expansion.form (fun J => G.val χ (N J)) (fun i => emb (χ.1 (inK _ (Q i).τ)).1 - 1) (fun i => 1 - emb (χ.1 (inK _ (Q i).φ)).1) =
          G.val χ e * val Δ χ fun j => (C j).mapRange (G.val χ) (map_zero _) := by
  have hT := G.level
  have := zpFinite hT
  have pT := G.self.1
  obtain ⟨w, hw⟩ := Crit.etale_nonempty ind hS
  have hZ := fr.defect ht hK hS hw
  obtain ⟨π, hπ⟩ : ∃ π, MatRep.ofChar ψ.toMonoidHom = π := ⟨_, rfl⟩
  have ap (g) : π g () () = ψ g := hπ ▸ ofChar_apply _ g
  have π1 {g} (h : ψ g = 1) : π g = 1 := by ext; simp [ap, h]
  have rep : π.IsRep ℤ_[p] S := ⟨PadicInt.p_nonunit, fun _ _ => by simpa only [ap] using P.isCont_char ψ, fun g ⟨w, n, m⟩ => π1 (pt.1 w n g m)⟩
  have eπ : π = (MatRep.ofChar (universalChar ℤ_[p] K.toSubgroup (S ∪ primes K Q))).map (evalAlgebraic (S ∪ primes K Q) ψ).toRingHom :=
    MonoidHom.ext fun g => Matrix.ext fun _ _ => by rw [MatRep.map_apply, map_apply, ValuationRingPoints.univ_apply]; exact (ap g).trans (evalAlgebraic_of hT pT g).symm
  obtain ⟨ν, hν⟩ := PointsOnArcs.descend pT
  have ta {g : K.toSubgroup} (h : eps p g = 1) : π.tate ℤ_[p] g () () = 1 ↔ ψ g = 1 := by simp [MatRep.tate_apply, epsChar_eq_one h, ap]
  obtain ⟨d, der, d0, d1⟩ := exists_deriv (t := .flip F τ) hT pT
  have r0 (v : {v // IsEps ψ fr (r v)}) := (r_zero (D (r v)) hT pT).2 v.2
  have hρ := isRep_universalChar ℤ_[p] hT
  obtain ⟨n, _, _, A, s, f, u, a, b, E, M, hr, hE⟩ := Gal.CyclotomicPoints.exists_split (evalAlgebraic (S ∪ primes K Q) ψ) (v := fun v : {v // IsEps ψ fr (r v)} => fr.place (r v))
    hZ hρ new eπ rep (fun i => π1 (one i)) (isDeepCoset hT) (sah_testGroup_of_ne_one π (fun g h _ => by simp [ap, ← hν, h]) (z := g) (by simpa [ap]))
    (sah_testGroup_of_ne_one _ (fun g h e => (ta e).2 (by simp [← hν, h])) (mt (ta g1).1 g2)) d der
    (fun q h => by
      have k {x} (m : x ∈ q.w.D ⊓ K.toSubgroup) := d0 (inK _ x) (by rw [inK_of_mem (Subgroup.mem_inf.1 m).2]; exact h.deep.2 m)
      simp only [ValuationRingPoints.univ_apply]; exact ⟨k (Gal.LineConditions.τ_loc h), k (Gal.LineConditions.φ_loc h)⟩)
    (fun v => have m : fr.place (r v) ∈ above p (Typ.flip F τ).conn := (lists fr _ ht hK).1.imp fun _ h => ⟨h.1.1, h.2⟩
      ⟨hS.pPlaces_subset (above_conn m), (·.2 m)⟩) (fun v w h => Subtype.ext (inj _ _ (fr.same _ _ h)))
    (fun v => chain (D (r v)).x (D (r v)).r) (fun _ => rel _) (fun v => ⟨fun _ m => chain_mem _ _ m, rel _ _ ∅ _ (.cobd (hρ.cont.tensor continuous_id (.const _)) nofun)⟩)
    (fun v g => DFunLike.congr_fun ((map_chain (D (r v)).x _ (evalAlgebraic _ ψ)).trans ((congrArg _ (funext (r0 v))).trans (map_zero _))) g) fun v => by
      obtain ⟨k, ne⟩ := d1 _ (r0 v)
      refine ⟨_, hπ ▸ (res_mem ..).2 (mem_Z (D (r v)) hT pT (v := Pi.single k (d ((D (r v)).r k))⁻¹) (by simp [r0 v])), ?_⟩
      have e (x : fr.H (r v)) : inK ((fr.place (r v)).D ⊓ K.toSubgroup) (decAt B (fr.base (r v)) x) = toLoc fr _ x := inK_of_mem _
      rw [Gal.evalChainOnCocycle, map_chain _ _ d, val_chain]; simp only [e, res_apply, Pres.u_x, dotProduct_single]
      simp [dotProduct, Pi.single_apply, ne]
  have cyc (i j) : Gal.IsCycle π ⊤ ((chain (D i).x (c i j)).mapRange G.x G.x.map_zero) := by
    rw [map_chain _ _ G.x]
    exact ⟨fun _ m => ⟨trivial, (chain_mem _ _ m).2⟩, (val_chain ..).trans (.trans (congrArg _ (funext fun k => by simp [cobd, mvec, mulVec, ap, Frame.loc])) ((R i).cyc j))⟩
  obtain ⟨Δ, e, N, gal, e0, eq, zero, ratio⟩ := Gal.CyclotomicPoints.exists_xi (evalAlgebraic (S ∪ primes K Q) ψ) M hT ⟨hZ.stable, hS.finite.subset (Set.image_mono hZ.subset)⟩ hw hρ (new.anti hZ.subset) eπ
    (rep.mono Set.subset_union_left) (fun i => ⟨rep.unr _ (τ_mem_inertiaOff (new.deep i) (new.not_mem i)), π1 (one i)⟩)
    (fun v m => eq_bot_iff.2 fun x h => (strict v m).elim fun g k => funext fun _ => by_contra fun (n : x () ≠ 0) => k.2 (by simpa [mvec, mulVec, ap, n] using congrFun (h g k.1) ()))
    hr hE G.j G.x (fun q => (G.lift _ (Subalgebra.algebraMap_mem _ (emb q)) q rfl).imp fun _ => And.left) G.xj (Sum.elim C fun v => chain (D (r v)).x (c (r v) none))
    (fun v => α (r v)) (fun v => β (r v)) (fun v => ((R _).rel v.2).1) (fun v => by
      obtain ⟨a, e⟩ := ((R _).rel v.2).2.1
      rw [map_chain _ _ G.j, ← map_smul _ (β _), ← e, map_add, map_smul, Sum.elim_inr, sub_add_cancel_left, neg_mem_iff, map_sum]
      exact sum_mem fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hC _ j⟩))
    (Sum.rec (fun j => (onto j).elim fun v e => by rw [Sum.elim_inl, hC v ⟨j, e⟩]; exact cyc _ _) fun v => cyc _ _) (C := rankOneFlipCocycles S (S ∪ primes K Q) fr ψ) fun h => by
      subst hπ
      refine and_congr_right fun m => ?_
      have cut (i) : _ ↔ ∀ j, (j = none → IsEps ψ fr i) → Gal.evalChainOnCocycle ((chain (D i).x (c i j)).mapRange G.x G.x.map_zero) h = 0 :=
        ((R i).cut _ (restrict_mem m.1 i)).trans (by simp only [Gal.evalChainOnCocycle, map_chain _ _ G.x, val_chain])
      refine ⟨fun k => Sum.rec (fun j => ?_) fun v => (cut _).1 (k _) _ fun _ => v.2, fun k j => ?_⟩ <;> obtain ⟨v, e⟩ := onto j
      swap; · rw [Sum.elim_inl, hC v ⟨j, e⟩]; exact (cut _).1 (k _) _ nofun
      have := (cut (r v)).2 (Option.rec (fun e => k (.inr ⟨v, e rfl⟩)) fun j _ => hC v j ▸ k (.inl j))
      unfold Frame.sub Frame.place Frame.H Frame.loc Frame.typ at this ⊢; rwa [e]
  have et : etale (.flip F τ) (S ∪ primes K Q) = etale (.flip F τ) S ∪ primes K Q := Set.union_diff_distrib.trans (congrArg _ (sdiff_eq_left.2 (Set.disjoint_left.2 fun w mw k => by
    obtain ⟨i, g, m, rfl⟩ := Set.mem_iUnion.1 mw
    exact new.not_mem i (by simpa using hS.stable _ (inv_mem m) _ (hS.pPlaces_subset (above_conn k))))))
  refine ⟨Δ, e, N, ⟨w, et ▸ .inl hw, et ▸ gal⟩, e0, hπ ▸ ⟨fun J => (map_ne_zero emb).trans (zero J), fun h m J J' => by rw [← map_mul, ← map_mul, ratio h m]⟩, fun χ => ?_⟩
  replace eq := congrArg (G.val χ) eq
  rw [map_mul, map_mul, form_map, Gal.map_app] at eq
  convert eq using 3
  iterate 2 funext i; simp only [Function.comp, G.hj, Gal.Koszul₄.X, Gal.Koszul₄.Y, ValuationRingPoints.univ_apply, map_sub, map_one, evalAlgebraic_of hT χ.2.1]
  exact congrArg (Gal.app · _) (funext fun _ => ((G.hj ..).trans (emb_evalAlgebraic hT χ.2.1 _)).symm)

theorem exists_rows {f} [NeZero f] (G : Germ T F τ ψ O) (ind : F.Induces τ) (sp : CanSpread (.flip F τ) K f) (𝒞 : Z.Coeffs B) {U} (wide : Wide (.flip F τ) K U) (le : T ⊆ U)
    (hyp : fr.Hyp (B.P false) ψ) (centre : B.wt ψ τ + B.wt ψ (Qb.conj * τ) = 1) (reg : Reg S fr ψ) (z i) :
    ∃ D : Pres T fr i, Gal.CyclotomicPoints.IsRel (.ofChar (universalChar ℤ_[p] K.toSubgroup T)) (chain D.x D.r) ∧ ∃ c α β, IsRows z G D c α β := by
  obtain ⟨D, D', ex, er, rel⟩ := exists_pres (fr := fr) sp.mu G.level wide.level le i
  have l := lists fr i sp.good sp.le
  refine ⟨D, rel, ?_⟩
  by_cases hP : fr.place i ∈ above p (B.P false)
  · refine rows_P G D (place_above.2 (Shapiro₂.mem_places.2 <| Exists.imp (fun _ => .inl) ((Shapiro₂.near_iff (Shapiro₂.induces₀ F)).2 ((Shapiro₂.near_iff ind).1 ⟨fr.s i, by
      simpa using (mem_embeddings_of_mem_typ fr i _).1 hP (l.2.off ⟨i, rfl⟩)⟩)))) sp.good sp.le hP hyp fun e => ?_
    obtain ⟨g, m, ne⟩ := reg.relaxed _ hP
    obtain ⟨s, rfl⟩ : ∃ s, Tate.toK (toLoc fr i s) = g := by obtain ⟨s, k⟩ := toLoc_surj fr i ⟨g.1, m, g.2⟩; exact ⟨s, congrArg Tate.toK k⟩
    exact ne (by rw [← loc_eq, e s.2]; exact (eps_eq (i := i) _).symm)
  refine rows_bar G D (place_above.2 (((Shapiro₂.conn_eq ind).le (place_above.1 l.1).1).resolve_left (mt place_above.2 hP))) sp.good sp.le hP hyp (reg.atPbar i hP) fun J _ _ s s1 s2 e => ?_
  obtain ⟨u, μ, mon, H⟩ := exists_epsilon ind rfl sp 𝒞 G.fixed wide D' z s s1 s2 e
  have sub : boundedHolomorphicSubalgebra₂ K U ≤ boundedHolomorphicSubalgebra₂ K T := fun y h χ pt σ _ γ u => h χ ⟨pt.1.mono le, pt.2⟩ σ γ (u.mono le)
  refine ⟨u, _, mon.map (Subalgebra.inclusion sub).toRingHom, fun y => ?_⟩
  obtain ⟨γ, γ0, δ, root, gam, H⟩ := H T y.χ y.k y.S y.X G.level le y.χ.2.1 y.crit (y.centre G.fixed centre) y.seq y.bk
  refine ⟨γ, δ, root_map.2 root, ⟨γ0, gam.mono fun m h I f c e => h I f c fun k => hP (place_above.2 (e.1 k))⟩, fun c Ω h w hc m => ?_⟩
  replace H := H c Ω h w hc m
  simp only [ex, er _ y.χ.2.1] at H
  simp only [CritPt.star, CritPt.fac, fun j : Fib fr i => j.2]; convert H

theorem allHasXi (P92 : P.P9_2 p) (P101 : P.PadicPeriodTheoremForCharacter p) (𝒞 : Z.Coeffs B) (hB : B.IsStd) (hF : F.IsStd) : AllHasXi F := by
  intro τ K ind fixed hK mu fr S ψ hS pt hyp centre ne reg ι _ _ Q new one
  have fl : Zeta.Flip.IsFlip (.flip F τ) false := ⟨hB, F, τ, hF, ind, rfl⟩
  have ht := Zeta.Flip.Join.good fl
  have hT : IsLevel K (S ∪ primes K Q) := hS.union (isPrimeSet_primes _ _)
  obtain ⟨O, _, ⟨G⟩⟩ := exists_germ (F := F) (τ := τ) hT fixed ⟨pt.1.mono Set.subset_union_left, pt.2⟩
  obtain ⟨z⟩ := P.Roots.nonempty (p := p)
  obtain ⟨g, g1, g2⟩ := exists_eps_eq_one_not_isOfFinOrder_of_wt_ne pt ne
  have data := Crit.data P92 P101 𝒞 hB hF ind hK fixed mu fr z
  obtain ⟨U, wide, le⟩ : ∃ U, Wide (.flip F τ) K U ∧ S ∪ primes K Q ⊆ U := by
    obtain ⟨W, _, _, _, _, _, _, _, fr', u, u', T₀, T₀', I, -, onto, -⟩ := data S ψ g hS pt g1 g2
    have l := hT.union I.zeta.level.1
    exact ⟨_, ⟨l, Crit.etale_nonempty ind l, onto.imp fun _ h => ⟨h.1.trans Set.subset_union_right, h.2⟩⟩, Set.subset_union_left⟩
  obtain ⟨f, f0, deg⟩ := Crit.mixed_deg ind
  have : NeZero f := ⟨f0⟩
  choose D rel c α β R using exists_rows G ind ⟨P101, P92, F.seven_le, ht, hK, mu, deg⟩ 𝒞 wide le hyp centre reg z
  choose r hr using frameIndex_surjective fr
  have ixe {j k} : ix fr j = ix fr k ↔ fr.base j = fr.base k := Subtype.ext_iff
  obtain ⟨C, hC⟩ : ∃ C : fr.Vec O, ∀ v (j : Fib fr (r v)), C j = chain (D (r v)).x (c (r v) (some j)) :=
    ⟨fun j => chain (D (r (ix fr j))).x (c (r (ix fr j)) (some ⟨j, ixe.1 (hr _).symm⟩)), fun v ⟨j, e⟩ => by obtain rfl := (ixe.2 e).trans (hr v); rfl⟩
  have := Classical.decPred fun v => IsEps ψ fr (r v)
  obtain ⟨Δ, e, N, xi, e0, num, eq⟩ := exists_numbers G ind ht hK hS reg.strict pt new one g1 (fun h => g2 (h ▸ .one)) (r := r) (fun v w h => by simpa only [hr] using ixe.2 h)
    (fun j => ⟨_, ixe.1 (hr _).symm⟩) rel R hC
  obtain ⟨e₁, ⟨E₁, n₁, h₁⟩, e₂, m₂, u, μ, mon, H⟩ := matches_rows G fl hK (xi.isForm B.odd ht hK hT) (matches_star G ind data ⟨g, g1, g2⟩ centre xi) C (fun v => α (r v))
    fun v => ⟨_, _, _, _, hr v, R _, hC v⟩
  obtain ⟨E, n, hE⟩ := mul_mem m₂ (G.mem (a := e * ∏ v : {v // ¬ IsEps ψ fr (r v)}, α (r v))
    (by rw [map_mul, map_prod]; exact mul_ne_zero e0 (Finset.prod_ne_zero_iff.2 fun v _ => (R _).unit v.2)))
  choose M hM using fun J => G.isNice (N J)
  refine ⟨E, fun J => E₁ * M J, u⁻¹, _, mon.map (Subalgebra.inclusion (bounded_le_nice fun _ => And.left)).toRingHom, n, ?_, fun χ m k S' X v cr seq bk lim => ?_⟩
  · simp only [map_mul, hM _ ⟨ψ, G.self⟩, ← G.hx]
    exact ⟨fun J => (mul_ne_zero_iff_left n₁).trans (num.zero J), fun h m J J' => by rw [mul_left_comm, num.ratio h m, mul_left_comm]⟩
  obtain ⟨s, star⟩ := fr.exists_isStar z (χ := χ) fun i => (bk.hyp i _).1 (place_above.2 (Set.mem_univ _)) ((lists fr i ht hK).2.off ⟨i, rfl⟩)
  obtain ⟨x, root, H⟩ := H ⟨⟨χ, m⟩, k, S', X, cr, seq, bk⟩ s v star lim
  refine ⟨_, root_map.2 root.inv, ?_⟩
  have a0 : G.val ⟨χ, m⟩ (∏ v : {v // IsEps ψ fr (r v)}, α (r v)) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun v _ h => bk.ne_eps _ (((R _).rel v.2).2.2 _ h)
  rw [AddChar.inv_apply', ← mul_inv, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero (u.val_isUnit k).ne_zero root.1), ← hE ⟨χ, m⟩, ← mul_right_inj' a0]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => IsEps ψ fr (r v))] at H
  replace eq := eq ⟨χ, m⟩
  simp only [Expansion.form, map_mul, mul_assoc, ← Finset.mul_sum, hM _ ⟨χ, m⟩, Pi.mul_apply, h₁] at H eq ⊢
  linear_combination -G.val ⟨χ, m⟩ e * H - atPt χ E₁ * eq

end ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
