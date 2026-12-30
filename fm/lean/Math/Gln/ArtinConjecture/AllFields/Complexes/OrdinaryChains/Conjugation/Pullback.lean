import Gln.ArtinConjecture.AllFields.Chains.PullbackLatticeHomotopy
import Gln.ArtinConjecture.AllFields.Chains.PullbackFace
import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.FundamentalFamilies
import Gln.ArtinConjecture.AllFields.Chains.Cuts.PeriodicDuality
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Cx.StageConjugation
open Ch Ch.Fn Ch.Pl
variable {R G Γ I J 𝒜 𝒜' B M W Y : Type} [CommRing R] [Group G] [Group Γ] [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]
  [AddCommGroup W] [Module R W] {𝔉 : Fib G I} {D : ℕ} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {f f' : List 𝒜 → List I → ℤ}
  {Ψ : Sys R Γ J B} {Φ : Sys R (G × Γ) (I × J) (Y → W)} {mv : G × Γ → Y → Y} {k : B → Y → W} {ℓ : J → Y → 𝒜}

theorem fund_comap (h : 𝔉.IsFund D α good f) (q : G ≃* G) (π : I ≃ I) (act : ∀ γ i, π (𝔉.act γ i) = 𝔉.act (q γ) (π i))
    (ok : ∀ t, 𝔉.ok (List.map π t) ↔ 𝔉.ok t) (bd : ∀ t, 𝔉.bd (List.map π t) ↔ 𝔉.bd t) {e : 𝒜 → 𝒜} (inj : Injective e)
    (ea : ∀ γ a, e (α γ a) = α (q γ) (e a)) (gd : ∀ a ∈ good, e a ∈ good) : 𝔉.IsFund D α good fun a t => f (a.map e) (t.map π) := by
  have st γ a : q γ ∈ stab α (List.map e a) ↔ γ ∈ stab α a := by simp only [Fn.mem_stab, List.forall_mem_map, ← ea, inj.eq_iff]
  have mv γ (t : List I) : (t.map (𝔉.act γ)).map π = (t.map π).map (𝔉.act (q γ)) := by simp [act]
  have g {a : List 𝒜} (g : ∀ x ∈ a, x ∈ good) : ∀ x ∈ a.map e, x ∈ good := List.forall_mem_map.2 fun x m => gd x (g x m)
  refine ⟨⟨h.valid, h.good_act, h.comm, funext fun _ => congrFun h.nil _, fun a m => ?_, fun γ a t => ?_, fun a m t ne b => ?_⟩, fun a m => ?_⟩
  · have P := h.per _ (g m)
    obtain ⟨T, hT⟩ := P.fin
    exact ⟨fun t n => by simpa only [List.length_map, ok, bd] using P.supp _ n, fun γ m t => by rw [mv, P.inv _ ((st γ a).2 m)],
      T.preimage _ π.injective.list_map.injOn, fun t n => by simpa only [Finset.mem_preimage, mv, st] using q.surjective.exists.1 (hT _ n)⟩
  · rw [← h.eqv (q γ) (a.map e), mv]; simp [comp_def, ea]
  · refine .trans ?_ ((h.closed _ (g m) (t.map π) (by simpa) (by rwa [bd])).trans (ArtinSoluble.Z.K.cob_map ..))
    rw [bdry_def, bdry_def]
    exact finsum_eq_of_bijective _ π.bijective.list_map fun u => by rw [Fn.inc_map π.injective]
  have nr : Cut.Near 𝔉 id id := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => h.valid.admissibleAnti₂ (by simp), fun _ _ _ => h.valid.bd_anti (by simp)⟩
  have E : Cut.IsPairHomotopyEquiv 𝔉 𝔉 π.symm q.symm := ⟨h.valid, h.valid,
    ⟨fun _ _ => π.injective (by simp [act]), fun s _ o => (ok _).1 (by simpa), fun s _ _ o => (bd _).1 (by simpa)⟩, π,
    ⟨act, fun s _ => (ok s).2, fun s _ _ => (bd s).2⟩, by simpa, by simpa⟩
  have du := h.dual _ (gd a m)
  refine (congrArg _ (funext fun t => ?_)).mp (E.isDual (Δ' := stab α [a]) (fun γ => by simpa using st (q.symm γ) [a]) du)
  rw [Fib.keep, Cut.push, finsum_eq_single _ (t.map π) fun u n => by rw [if_neg (by rintro rfl; simp at n), zero_mul],
    if_pos (show (t.map π).map π.symm = t by simp), one_mul, ← ok, ← bd]
  exact ite_eq_left_iff.2 fun n => (not_imp_comm.1 (fun z => (du.supp _ z).2) n).symm

theorem pull_cut (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) {s b} (hb : b ∈ Ψ.sub s) {Z : Set Y} (hZ : ∀ z ∈ Z, Z = {y | s.map (ℓ · y) = s.map (ℓ · z)}) (r) (ne : r ≠ [])
    (ok : 𝔉.ok (r.map Prod.fst)) (le : r.map Prod.snd ⊆ s) :
    Z.indicator (k b) ∈ Φ.sub r ∧ (𝔉.bd (r.map Prod.fst) ∨ b ∈ Ψ.null s → Z.indicator (k b) ∈ Φ.null r) := by
  obtain rfl | ⟨z, m⟩ := Z.eq_empty_or_nonempty
  · rw [Set.indicator_empty']; simp
  · rw [hZ z m]; exact ⟨h.sub s b hb _ r ne ok le, h.null s b hb _ r ne ok le⟩

theorem pull_relabel (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) {α' : G →* Equiv.Perm 𝒜'} {good'} {e : 𝒜 → 𝒜'} (inj : Injective e) (ea : ∀ γ a, α' γ (e a) = e (α γ a))
    (gd : e '' good ⊆ good') : 𝔉.IsPull α' good' Ψ Φ mv k fun j y => e (ℓ j y) :=
  { h with
    lat := fun j b m y n => ⟨gd ⟨_, (h.lat j b m y n).1, rfl⟩, fun γ => by rw [ea, (h.lat j b m y n).2]⟩
    fin := fun s ne b m => let ⟨T, t⟩ := h.fin s ne b m; ⟨T.image (List.map e), fun y n => (t y n).imp fun γ m => Finset.mem_image.2 ⟨_, m, by simp [ea]⟩⟩
    sub := fun s b m a r ne ok le => (pull_cut h m (by rintro z rfl; simp [inj.eq_iff]) r ne ok le).1
    null := fun s b m a r ne ok le => (pull_cut h m (by rintro z rfl; simp [inj.eq_iff]) r ne ok le).2 }

variable (R Γ J B W Y) in
theorem pull_sign (hf : 𝔉.IsFund D α good f) (hf' : 𝔉.IsFund D α good f') : ∃ u : ℤˣ, ∀ {Ψ : Sys R Γ J B} {Φ : Sys R (G × Γ) (I × J) (Y → W)} {mv k ℓ},
    𝔉.IsPull α good Ψ Φ mv k ℓ →
      Htpy R D (Ψ.desc fun s b => 𝔉.pull D f ℓ Φ.of s (k b)) ⇑(((u : ℤ) : R) • Ψ.desc fun s b => 𝔉.pull D f' ℓ Φ.of s (k b)) := by
  obtain ⟨u, F, hF, l, r⟩ := hf.glue hf' hf.comm
  refine ⟨u, fun {Ψ Φ mv k ℓ} h => ?_⟩
  have P {e} := pull_relabel h (α' := (Equiv.Perm.sumCongrHom 𝒜 𝒜).comp (α.prod α)) (good' := .inl '' good ∪ .inr '' good) (e := e)
  have a := P Sum.inl_injective (fun _ _ => rfl) Set.subset_union_left
  have b := P Sum.inr_injective (fun _ _ => rfl) Set.subset_union_right
  convert a.htpy b hF.1 (fun j _ _ a => (Set.finite_singleton a.swap).subset (by rintro _ ⟨y, ⟨-, rfl⟩, rfl⟩; rfl))
    (fun s _ m _ _ => pull_cut h m (by rintro z ⟨rfl, rfl⟩; simp)) using 2
  · simp only [Fib.pull, ← l, List.map_map]; rfl
  refine Sys.hom_ext fun s _ x m => ?_
  rw [LinearMap.smul_apply, (h.isCo_pull hf'.1 Φ.isCo_of).desc_of m, (b.isCo_pull hF.1 Φ.isCo_of).desc_of m,
    ← (Fib.pull_lin Φ.isCo_of.lin s).smul _ _ (h.pullable hf'.1 m)]
  have (v : List J) y t : F (v.map fun j => .inr (ℓ j y)) t = f' (v.map (ℓ · y)) t * u := by
    rw [mul_comm]; exact .trans (by rw [List.map_map]; rfl) (congrFun (r _) t)
  simp only [Fib.pull, this, mul_smul, Pi.smul_apply, Int.cast_smul_eq_zsmul]

theorem pull_iso (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) (hf : 𝔉.IsFam D α good f) {π : I → I} (bij : Bijective π) {q : G → G} (su : Surjective q)
    (act : ∀ γ i, π (𝔉.act γ i) = 𝔉.act (q γ) (π i)) {ι : J → J} {s b} (hb : b ∈ Ψ.sub (List.map ι s)) {η η' : _ → (Y → W) → M} (hη : Φ.IsCo η) {x}
    (e : ∀ u t r, η (List.map (Prod.map π ι) r) (coef f ℓ (k b) (List.map ι u) (List.map π t)) = η' r (coef f' ℓ x u t)) :
    𝔉.pull D f ℓ η (s.map ι) (k b) = 𝔉.pull D f' ℓ η' s x := by
  simp only [pull_eq, Pl.diag, ← List.map_take, ← List.map_drop, List.length_map]
  refine Finset.sum_congr rfl fun n _ => congrArg _ ((PullbackFace.sum_iso hf.valid bij su act fun γ t => ?_).trans (congrArg _ (funext fun t => ?_)))
  swap
  · simp only [eilenbergZilber_list_map, e]
  have hu := List.map_subset ι (List.take_subset (n + 1) s)
  have a := coef_act h hf hb hu (γ, 1) t
  simp only [h.base.ρ_one, h.base.list_one] at a
  conv_lhs => rw [a, ← h.base.list_one ((s.drop n).map ι), eilenbergZilber_list_map, ← h.act (γ, 1)]
  refine sh_congr fun r o => ?_
  have m := (coef_sub h hf hb hu (t := t) (r := r) (o.mono (List.Subset.refl _) (List.map_subset ι (List.drop_subset n s)))).1
  exact hη.inv _ _ _ m (h.valid.sub_act _ _ _ m)

end ArtinAllFields.Cx.StageConjugation
