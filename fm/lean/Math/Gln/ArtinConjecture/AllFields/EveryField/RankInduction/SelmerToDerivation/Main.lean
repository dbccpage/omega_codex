import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SelmerToDerivation.LocalConditions
import Gln.ArtinConjecture.AllFields.GaloisPoints.Derivations.Twists
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.UnramifiedCochains
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.SelmerToDerivation
open Gal Gal.Det ArtinSoluble ArtinSoluble.CA Filter Ideal.Quotient ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFieldsProofs.BlockSelmerTransfer (hTwo)
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.ArtinAllFieldsProofs.BlockSelmerTransfer.derivation_of_selmer_cocycle (h : IsBase A 𝔶) [𝔶.IsPrime] (C : Cut n) (X : Finset D.K.Prime) (S₀ : A.Level)
    (h₀ : core O n D S₀.1 ≤ 𝔶) :
    ∀ᶠ S in far A, ∀ (hs : sols O n S ≤ 𝔶) (T : D.K.Lev), S ≤ T → T.primes = S.primes ∪ X →
    ∀ {σ : Type} [Fintype σ] (v : σ → Place p), IsReps D.K.G T.set v →
    let B₀ := 𝒰 O D.K n ⧸ 𝔶
    let ρ : ArtinSoluble.MatRep D.K.G (EntryCentralTwistIndex n) (Kap 𝔶) := adjointTwistRep (xRep h hs)
    let L := selmerLocalCondition (K := D.K.G) (A₀ := B₀) v ρ (pPlaces p) {w | w ∈ S₀.1 ∨ D.K.prime w ∈ X} {w | w ∉ S}
    ∀ d₁ ∈ Tan ((toKap 𝔶).comp (C.constituentSubMap O _)) (sols O C.k S ∪ Set.range (toLoc O D.K C.k)),
    ∀ d₂ ∈ Tan ((toKap 𝔶).comp (C.other O _)) (sols O C.k' S ∪ Set.range (toLoc O D.K C.k')),
    (∃ N : Submodule B₀ (Kap 𝔶), N.FG ∧ (∀ r, d₁ r ∈ N) ∧ ∀ r, d₂ r ∈ N) →
    ∀ hh ∈ ArtinSoluble.MatRep.cocycles B₀ ρ T.set, (∃ x ∈ L, ∀ i, (x i).1 = ArtinSoluble.Tate.loc (v i) hh) →
      (∀ g, twoBlockCoordMap C (hh g) = hTwo C d₁ d₂ g) →
        ∃ d ∈ Tan (toKap 𝔶) (sols O n S ∪ Set.range (toLoc O D.K n)), ∃ ψ ∈ S.homs (Kap 𝔶), ∃ s : WildPrime D.K → Kap 𝔶,
          (∃ N : Submodule B₀ (Kap 𝔶), N.FG ∧ (∀ r, d r ∈ N) ∧ (∀ g, ψ g ∈ N) ∧ ∀ v, s v ∈ N) ∧
          (∀ v, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ψ g = 0) ∧ (∀ r, d (C.constituentSubMap O _ r) = d₁ r) ∧
          let P := (uS O D.K C.k').map ((toKap 𝔶).comp (C.other O _))
          (uS O D.K C.k').map (fun r => d (C.other O _ r) - d₂ r) = { P.tw ψ with j := fun v => scalarTwistElement (s v) (P.j v) } := by
  refine eventually_map.2 (.of_forall ?_)
  rintro ⟨S, lev⟩ hs T - hT σ _ v reps
  dsimp only at hs hT ⊢
  rintro d₁ h₁ d₂ h₂ ⟨N₁, fg₁, b₁, -⟩ y coc sel q
  have : IsDomain (𝒰 O D.K n ⧸ 𝔶) := Ideal.Quotient.isDomain 𝔶
  have : Nontrivial (Kap 𝔶) := Field.toNontrivial
  have : IsCNL (𝒰 O D.K n ⧸ 𝔶) := isCNL_of_surjective_of_nontrivial (factor hs) (factor_surjective hs)
  have := Summands₂.mk_local h.prime.ne_top
  have ker {r} : toKap 𝔶 r = 0 ↔ r ∈ 𝔶 := (IsFractionRing.to_map_eq_zero_iff (R := 𝒰 O D.K n ⧸ 𝔶)).trans eq_zero_iff_mem
  have eqn {r} (e : Cond.Eqn O (.diag { zero := .univ, modp := True }) (uS O D.K n).toLoc r) : toKap 𝔶 r = 0 :=
    ker.2 (h₀ (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span e))))
  have : CharP (Kap 𝔶) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa only [map_natCast] using eqn (.modp (p : O) trivial IsScal.p_mem))
  have P : IsSolutionAtZero S (toKap 𝔶).toRingHom := ⟨fun _ m => ker.2 (hs m), fun j => eqn (.zero j trivial)⟩
  have kill (r) (m : r ∈ sols O n S) : mkₐ O 𝔶 r = 0 := eq_zero_iff_mem.2 (hs m)
  have ct (a : ElementCoordinate n) : IsCont (𝒰 O D.K n ⧸ 𝔶) fun g => a.val (((uS O D.K n).map (toKap 𝔶)).x g) :=
    ((tanSol_of_tan (mkₐ O 𝔶) S kill (zero_mem _) Submodule.fg_bot fun _ => zero_mem _).cont a).1
  have cls (w : TamePrime D.K) (m : w.1 ∈ S.primes) : w.1.place ∈ A.set := (lev.mem _ (S.mem_primes.1 m)).resolve_left w.2
  have e : ⇑(xRep h hs) = lx (toKap 𝔶) := funext fun g => (P.alg g).symm
  have cx : IsCont (𝒰 O D.K n ⧸ 𝔶) (lx (toKap 𝔶)) := P.cont ct
  have un : ∀ g ∈ inertiaOff D.K.G S.set, lx (toKap 𝔶) g = 1 := fun _ => P.unr
  generalize xRep h hs = R at e coc sel
  rw [← e] at cx un
  have H := of_selmer (S := S) (T := T) (A := 𝒰 O D.K n ⧸ 𝔶) (K := Kap 𝔶) (h := y) (Z := {w | w ∈ S₀.1 ∨ D.K.prime w ∈ X}) reps (R := R) cx un
  replace H := H coc
  replace H := H (by exact sel)
  obtain ⟨mv, add, unr, wild, old⟩ := H
  rw [e] at mv wild
  obtain ⟨t, ht, key⟩ := P.exists_join C ct (fun w m i l e => by_contra fun ne => h.sep (cls w m) ne (ker.1 ((map_sub ..).trans (sub_eq_zero.2 e))))
    (fun w m => Framed.tau_comm (Setting.Cls.isDeep (cls w m) _)) (fun w g i l ne => eqn (.cut w g i l ⟨min i.1 l.1, trivial, by omega⟩)) (eqn .w) h₁ h₂ mv unr wild q
  obtain ⟨N, fg, b⟩ := bounded ht
  obtain ⟨d, hd, eq, N, fg, b⟩ := exists_tan_of_tanSol (mkₐ O 𝔶) S kill ht fg b
  obtain ⟨ours, other⟩ := key d hd eq
  obtain ⟨M, fg', b', -⟩ := coc.cont.apply last
  refine ⟨d, hd, (y · last), GaloisPointDerivations.mem_homs add (coc.cont.apply last) unr, fun _ => 0,
    ⟨_, fg.sup fg', fun r => Submodule.mem_sup_left (b r), fun g => Submodule.mem_sup_right (b' g), fun _ => zero_mem _⟩, ?_, fun r => sub_eq_zero.1 ?_, other⟩
  · rintro w (a | a) g m
    · exact ((wild ⟨w, a⟩).choose_spec ⟨g, m⟩).2
    · exact old w (hT ▸ Finset.mem_union_right _ a) (fun u e => .inr (e ▸ a)) g m
  have := Rep.local_comp (mkₐ O 𝔶) (C.constituentSubMap O D.K)
  exact LinearMap.congr_fun (tan_eq_of_tanSol ((mkₐ O 𝔶).comp (C.constituentSubMap O D.K)) (s' := ∅) (sub_mem (P.tan_sub hd (Summands₂.cut_le C)) h₁) (zero_mem _) (fg.sup fg₁)
    (fun r => Submodule.sub_mem_sup (b _) (b₁ r)) (fun _ => zero_mem _) ours) r

end ArtinAllFields.EF.RankInduction₂.SelmerToDerivation
