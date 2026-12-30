import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.SolutionCharacters
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Flow
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.ConstantCorank
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Square
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {O : Type} [CommRing O] [IsScal p O]
  {𝔭 𝔮 𝔶 𝔷 : Ideal (𝒰 O D.K n)} {i l : Fin (n + 1)}

theorem tan_sat {R B : Type} [CommRing R] [CommRing B] [NoZeroDivisors B] [Algebra O R] [Algebra O B] {f : R →ₐ[O] B} {s d} (hd : d ∈ Tan f s) {𝔶 : Ideal R}
    (q : 𝔶.IsPrime) (le : RingHom.ker f ≤ 𝔶) (ge : sat (.span s) 𝔶 ≤ RingHom.ker f) {a} (m : a ∈ sat (.span s) 𝔶) : d a = 0 := by
  obtain ⟨u, hu, h⟩ := (mem_sat q).1 m
  have : d (u * a) = 0 := Submodule.span_induction (p := fun x _ => d x = 0) hd.2 d.map_zero (by simp +contextual)
    (fun c x m z => by simp [hd.1, z, show f x = 0 from ge (le_sat q m)]) h
  simpa [hd.1, show f a = 0 from ge m, show f u ≠ 0 from mt (@le u) hu] using this

namespace Model
variable (M : Model S 𝔭) (N : Model T 𝔮)

theorem exists_map (h : S ≤ T) (le : 𝔮 ≤ 𝔭) : N.z.ker ≤ (M.z.at h).ker ∧ ∃ π : N.B →+* M.B, (∀ a, π (N.f a) = M.f a) ∧ ∀ a, M.φ (lower n _ h a) = π (N.φ a) := by
  obtain ⟨π, hπ⟩ : ∃ π : N.B →+* M.B, ∀ a, π (N.f a) = M.f a :=
    ⟨_, N.f.toRingHom.liftOfSurjective_comp_apply N.surj ⟨M.f.toRingHom, fun a z => (M.ker a).2 (le ((N.ker a).1 z))⟩⟩
  have := IsLocalHom.of_surjective π (M.surj.forall.2 fun a => ⟨_, hπ a⟩)
  have e : M.φ.comp (lower n _ h) = π.comp N.φ := Y.hom_ext (by
    rw [Univ.map_comp, Univ.map_comp, universalPoint_map_lower, M.pt, N.pt, ← Univ.map_comp]; exact congrArg _ (funext hπ).symm)
  exact ⟨fun a z => M.mem_ker.2 ((RingHom.congr_fun e a).trans (by simp [N.mem_ker.1 z])), π, hπ, RingHom.congr_fun e⟩

theorem exists_der (h : S ≤ T) (le : 𝔮 ≤ 𝔭) {d} (hd : d ∈ Tan M.f 𝔮) :
    ∃ δ ∈ Gal.Der (M.z.f.comp (lower n _ h)) N.z.ker, ∀ {y a}, N.φ y = N.f a → δ y = algebraMap M.B M.z.k (d a) := by
  obtain ⟨-, π, hπ, e⟩ := M.exists_map N h le
  choose s hs using fun y => N.surj (N.φ y)
  have E {y a} (e : N.φ y = N.f a) : d (s y) = d a := by
    rw [← sub_eq_zero, ← map_sub]; exact hd.2 _ ((N.ker _).1 (by rw [map_sub, hs, e, sub_self]))
  refine ⟨fun y => algebraMap M.B M.z.k (d (s y)), ⟨fun x y => ?_, fun x y => ?_, fun y m => ?_⟩, fun e => congrArg _ (E e)⟩
  · simp only [@E (x + y) (s x + s y) (by simp [hs]), map_add]
  · simp only [@E (x * y) (s x * s y) (by simp [hs]), hd.1, map_add, map_mul, RingHom.comp_apply, M.zf, e, ← hs, hπ]
  · simp only [@E y 0 (by simp [N.mem_ker.1 m]), map_zero]

theorem far_drop (h : IsBase A 𝔶) (q : 𝔷.IsPrime) (zy : 𝔷 ≤ 𝔶) (pz : 𝔭 ≤ 𝔷) (dp : S.IsDeep) (l1 : S.L1) (lt : i < l) {β γ} (hβ : β ∈ M.z.arrows i l) (hγ : γ ∈ M.z.arrows l i)
    (nβ : β.1 ∉ GaloisPointDerivations.own M.Q i l) (nγ : γ.1 ∉ GaloisPointDerivations.own M.Q l i) (𝔞 : Ideal (𝕃 O D.K n)) : ∀ᶠ T in far A, S ≤ T → ∀ 𝔮 ≤ 𝔭,
      𝔮 = sat (sols O n T ⊔ 𝔞.map (toLoc O D.K n)) 𝔷 → ∀ N : Model T 𝔮, GaloisCoincidences.rk (GaloisCoincidences.std D.K i l) i l N.z ≠ GaloisCoincidences.rk (GaloisCoincidences.std D.K i l) i l M.z := by
  have le := pz.trans zy
  obtain ⟨e, he, stuck⟩ := exists_stuck dp l1 M.zero lt.ne hβ hγ
  have hP := M.z.isPt.toIsFlagged
  have ht := (I0_le_iff.1 M.zero).2
  have pP (x) := M.sol.pKer (g := x) (M.char ▸ zero_mem _) (small M.f)
  have pχ (j) : ProP S (M.z.pt.χ j) := fun x m g => by
    simp only [M.χ_eq, Q, GPt.χ_map]; simp only [GPt.χ, gp, M.sol.rep.mul, pP x m, groupMul_one]
  have pA {i l β} (hβ : β ∈ M.z.arrows i l) : ProP S β.1 := proP_of_diff hβ.2.1 (fun x g => M.z.pt.ratio i l g * β.1 x) hβ.1
    (fun x m => by simp [hβ.2.2.1 x m]) fun _ x m g => by simp only [GPt.ratio, pχ i x m g, (pχ l).inv x m g]
  have coc {i l β} (hβ : β ∈ M.z.arrows i l) : GaloisPointDerivations.Coc M.Q i l β.1 := by simpa only [GaloisPointDerivations.Coc, GPt.ratio, M.χ_eq] using hβ.1
  have ce (g h) : e (g * h) = e g + e h + γ.1 g⁻¹ * β.1 h := by simp [he.mul]
  have pe : ProP S e := proP_of_diff he.cont (fun x g => e x + γ.1 g⁻¹ * β.1 x) (by simp [ce, add_assoc])
    (fun x m => by simp [he.unr x m, hβ.2.2.1 x m]) fun _ x m g => by simp only [(pA hγ).inv x m g]
  have cls : Gal.Det.IsCls S M.B (GaloisPointDerivations.th M.z.pt i l β.1 γ.1 e) :=
    ⟨M.cont ((((hP.cont_y i i).sub (hP.cont_y l l)).mul he.cont).add (((hP.cont_y i i).mul hγ.2.1).mul hβ.2.1)),
      fun g h => by obtain ⟨_, _, q⟩ := GaloisPointDerivations.th_mul hP ht hβ.1 hγ.1 ce; simp only [q]; ring,
      fun g h m => by simp [GaloisPointDerivations.th, hβ.1 g h, hγ.1 g h, ce, GaloisPointDerivations.χ_mul hP ht, GaloisPointDerivations.χ_unr hP m, hβ.2.2.1 h m, hγ.2.2.1 h m, he.unr h m]⟩
  have no : ¬ KillsSq M.Q (GaloisPointDerivations.th M.z.pt i l β.1 γ.1 e) := fun k => one_ne_zero (α := Unit → M.z.k) <|
    GaloisPointDerivations.th_indep₀ (P := M.Q) ⟨by simp only [Q, GPt.map_x, gp, M.sol.rep.one]; ext <;> simp [Matrix.one_apply], fun _ _ => by simp only [Q, GPt.map, gp, M.sol.rep.mul, map_groupMul]⟩
      (funext fun j => (congrArg (algebraMap M.B M.z.k) (congrFun M.t j)).trans (map_zero _)) (M.spans h le) (side := false) (i := fun _ => i) (l := fun _ => l) (e := fun _ => e) (fun _ => by simpa [Out])
      (fun _ => coc hβ) (fun _ => coc hγ) (fun _ => ce)
      (fun _ a m => by_contra fun ne => nβ ((Submodule.smul_mem_iff _ ne).1 (by simpa [Pi.smul_def] using m))) (fun _ => nγ) 1
      (by simpa only [KillsSq, GaloisPointDerivations.th, M.χ_eq, Fintype.sum_unique, Pi.one_apply, one_mul] using k)
  have sep (v : D.K.Prime) (m : v.place ∈ A.set) : Function.Injective fun i => M.Q.χ i (frob v) :=
    fun _ _ e => by_contra fun ne => h.sep m ne (le (M.eq_iff.1 e))
  filter_upwards [far_isLevel, far_flow (Q := M.Q) M.f rfl M.sol M.t pP rfl sep cls
    (fun x m g => by simp only [GaloisPointDerivations.th, pχ _ x m g, pe x m g, pA hβ x m g, pA hγ x m g]) no] with T lev H ST 𝔮 le' eq N rk
  obtain ⟨d, hd, loc, old, c, new, ne⟩ := H ST
  obtain ⟨δ, hδ, E⟩ := M.exists_der N ST le' (d := d) ⟨hd.1, fun a m => by
    have := (IsFractionRing.injective M.B M.z.k).isDomain _
    rw [← Ideal.span_eq (sols O n T), Ideal.map, ← Ideal.span_union] at eq
    refine tan_sat (f := M.f) ?_ q (fun a z => pz ((M.ker a).1 z)) (fun a z => (M.ker a).2 (le' (eq.ge z))) (eq.le m)
    exact ⟨hd.1, fun a m => m.elim (hd.2 a) fun ⟨x, _, e⟩ => e ▸ loc x⟩⟩
  refine ne (stuck T ST lev.2 (fun w m => ?_) N.z N.zero (M.exists_map N ST le').1 rk (δ, 0)
    ⟨⟨hδ.1, hδ.2.1, Set.forall_mem_range.2 fun j => hδ.2.2 _ (N.zero (GaloisCoincidences.t_mem j))⟩, fun _ _ => zero_mem _, fun _ _ _ => rfl, fun v m j => ?_, fun v m g hg j k => ?_⟩
    hδ.2.2 c fun w m j => (E (N.φ_χ j _)).trans (by rw [M.χ_eq]; exact new w m j))
  · rw [Finset.mem_sdiff] at m
    have a := (lev.1.mem _ (T.mem_primes.1 m.1)).resolve_left fun h => m.2 (Wild.mem h S)
    exact ⟨fresh_of_mem a m.2, M.χ_eq ▸ sep w a⟩
  · exact (E (a := (gp (uS O D.K n)).η v j) (congrArg (·.η v j) N.pt)).trans (by rw [(old v m j).1, map_zero])
  · have := congrArg (fun P => (P.loc v g).y j k) N.pt
    simp only [GPt.loc_map, diagonalPoint_loc, El.map_y, Matrix.map_apply] at this
    refine (E this).trans ?_
    by_cases e : j = k <;> simp [dg, e, algebraCommutator, (old v (m.elim (·.mem S) id) k).2 g hg]

end Model

theorem arrows_mem_own_or_arrows_mem_own (h : IsBase A 𝔶) (q : 𝔷.IsPrime) (zy : 𝔷 ≤ 𝔶) (𝔞 : Ideal (𝕃 O D.K n)) {𝔭 : D.K.Lev → Ideal (𝒰 O D.K n)}
    (gen : ∀ᶠ S in far A, 𝔭 S = sat (sols O n S ⊔ 𝔞.map (toLoc O D.K n)) 𝔷 ∧ 𝔭 S ≤ 𝔷 ∧ Nonempty (Model S (𝔭 S))) (lt : i < l) :
    ∀ᶠ S in far A, ∀ M : Model S (𝔭 S), (∀ β ∈ M.z.arrows i l, β.1 ∈ GaloisPointDerivations.own M.Q i l) ∨ ∀ γ ∈ M.z.arrows l i, γ.1 ∈ GaloisPointDerivations.own M.Q l i := by
  obtain ⟨s, ev, H⟩ := (gen.and far_isLevel).exists_mem
  have anti {S T} (a : S ∈ s) (c : T ∈ s) (l : S ≤ T) : 𝔭 T ≤ 𝔭 S := by
    rw [(H S a).1.1, (H T c).1.1]; exact sat_mono (sup_le_sup_right (sols_anti l) _) le_rfl
  obtain ⟨⟨S₀, M₀⟩, m₀, min⟩ := (measure fun x : Σ S, Model S (𝔭 S) => GaloisCoincidences.rk (GaloisCoincidences.std D.K i l) i l x.2.z).wf.has_min {x | x.1 ∈ s}
    ((Filter.nonempty_of_mem ev).elim fun S m => ⟨⟨S, (H S m).1.2.2.some⟩, m⟩)
  filter_upwards [ev, far_ge (H S₀ m₀).2.1, far_L1] with S m ge l1 M
  by_contra! ⟨⟨β, hβ, nβ⟩, γ, hγ, nγ⟩
  obtain ⟨T, drop, ST, m'⟩ := ((M.far_drop h q zy (H S m).1.2.1 (H S m).2.2 l1 lt hβ hγ nβ nγ 𝔞).and ((far_ge (H S m).2.1).and ev)).exists
  obtain ⟨N⟩ := (H T m').1.2.2
  have a := (rk_mono M.zero (M₀.exists_map M ge (anti m₀ m ge)).1 _).trans_eq (GaloisCoincidences.rk_at M₀.zero ge (H S m).2.2 (GaloisCoincidences.std D.K i l) i l)
  have c := (rk_mono N.zero (M.exists_map N ST (anti m m' ST)).1 _).trans_eq (GaloisCoincidences.rk_at M.zero ST (H T m').2.2 (GaloisCoincidences.std D.K i l) i l)
  exact min ⟨T, N⟩ m' ((c.lt_of_ne (drop ST _ (anti m m' ST) (H T m').1.1 N)).trans_le a)

theorem associatedObject_eq {k : Type} [Field k] (Q : GPt D.K n k) : ∃ s : Finset (D.K.G → k), GaloisPointDerivations.own Q i l = .span k s ∧ s.card ≤ GaloisCoincidences.adj i l + 1 := by
  classical
  unfold GaloisPointDerivations.own
  by_cases a : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1
  · exact ⟨{fun g => Q.ratio i l g - 1, Q.entry i l}, congrArg (Submodule.span k) (by ext; simp [a]), by simp [GaloisCoincidences.adj, a, Finset.card_le_two]⟩
  · exact ⟨{fun g => Q.ratio i l g - 1}, congrArg (Submodule.span k) (by ext; simp [a]), by simp⟩

theorem Model.corank_le (M : Model S 𝔭) (h : ∀ β ∈ M.z.arrows i l, β.1 ∈ GaloisPointDerivations.own M.Q i l)
    (free : ∀ v, Wild v → up v = decide (l < i) → ∃ g ∈ Dec v, M.Q.χ i g ≠ M.Q.χ l g) : M.z.corank i l ≤ GaloisCoincidences.adj i l := by
  obtain ⟨s, e, card⟩ := associatedObject_eq (i := i) (l := l) M.Q
  rw [e] at h
  refine Nat.sub_le_of_le_add ((LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.fst M.z.k _ _).restrict h) ?_).trans ((finrank_span_finset_le_card s).trans card))
  refine (injective_iff_map_eq_zero _).2 fun ⟨β, hβ⟩ z => ?_
  replace z : β.1 = 0 := congrArg Subtype.val z
  refine Subtype.ext (Prod.ext z (funext fun v => (em _).elim (fun w => ?_) (hβ.2.2.2.2.2 v)))
  obtain ⟨g, m, ne⟩ := free v w.1 w.2
  simpa [z, sub_eq_zero, (GaloisCoincidences.specialFibreEquations_pt M.zero).ratio_eq, M.χ_eq, ne] using hβ.2.2.2.2.1 v w g m

theorem far_corank (h : IsBase A 𝔶) (q : 𝔷.IsPrime) (zy : 𝔷 ≤ 𝔶) (𝔞 : Ideal (𝕃 O D.K n)) {𝔭 : D.K.Lev → Ideal (𝒰 O D.K n)}
    (gen : ∀ᶠ S in far A, 𝔭 S = sat (sols O n S ⊔ 𝔞.map (toLoc O D.K n)) 𝔷 ∧ 𝔭 S ≤ 𝔷 ∧ Nonempty (Model S (𝔭 S))) :
    ∀ᶠ S in far A, ∀ i l, i < l → ∀ M : Model S (𝔭 S), (∀ v, Wild v → ∃ g ∈ Dec v, M.Q.χ i g ≠ M.Q.χ l g) →
      M.z.corank i l ≤ if i.1 + 1 = l.1 then 1 else 0 := by
  refine eventually_all.2 fun i => eventually_all.2 fun l => eventually_imp_distrib_left.2 fun lt => ?_
  filter_upwards [arrows_mem_own_or_arrows_mem_own h q zy 𝔞 gen lt, far_isLevel] with S H lev M free
  refine le_trans (b := GaloisCoincidences.adj i l) ((H M).elim (fun o => M.corank_le o fun v w _ => free v w) fun o => ?_) (if_congr (by omega) rfl rfl).le
  rw [corank_symm M.zero lev.2, GaloisCoincidences.adj_comm]
  exact M.corank_le o fun v w _ => (free v w).imp fun _ => And.imp_right Ne.symm

end ArtinAllFields.EF.Sh.RegularPoints
